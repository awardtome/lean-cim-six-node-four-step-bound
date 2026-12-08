import Std
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace CIM24

abbrev Mask := UInt64
def full : Mask := ((1 : Mask) <<< (57 : Mask)) - (1 : Mask)
def subs : Array Nat := ((List.range 64).filter (fun m => m &&& (m-1) != 0)).toArray
def subindex (s : Nat) := (subs.findIdx? (· == s)).getD 0
def singleton (j : Nat) : Mask := 1 <<< j.toUInt64
def allPerms : Array (Array Nat) :=
  (List.range 6).foldl (fun ps _ =>
    ps.flatMap (fun p => ((List.range 6).filter (fun j => !p.contains j)).toArray.map p.push)) #[#[]]
def encSub (p : Array Nat) (s : Nat) : Nat :=
  (List.range 6).foldl (fun r i => if s.testBit i then r ||| (1 <<< p[i]!) else r) 0
def dst (p : Array Nat) : Array Mask := subs.map (fun s => singleton (subindex (encSub p s)))
def table (p : Array Nat) : Array (Array Mask) :=
  let d := dst p
  (Array.range 8).map fun k =>
    (Array.range 256).map fun b =>
      (List.range 8).foldl (fun t i => if b.testBit i then t ||| d[k*8+i]?.getD 0 else t) 0
@[inline] def chunk (x : Mask) (k : UInt64) : Nat := ((x >>> k) &&& 255).toNat
@[inline] def move (p : Array (Array Mask)) (x : Mask) : Mask :=
  p[0]![chunk x 0]! ||| p[1]![chunk x 8]! ||| p[2]![chunk x 16]! |||
    p[3]![chunk x 24]! ||| p[4]![chunk x 32]! ||| p[5]![chunk x 40]! |||
    p[6]![chunk x 48]! ||| p[7]![chunk x 56]!
def tables := allPerms.map table

def parentMask (m j : Nat) := (m >>> (j*(j-1)/2)) &&& ((1 <<< j)-1)
def localCoord (j p : Nat) : Mask :=
  (List.range (1 <<< j)).foldl (fun r s =>
    if s != 0 && (s &&& p) == s then r ||| singleton (subindex (s ||| (1 <<< j))) else r) 0
def canonical : Array Mask :=
  let m := (Array.range 6).map fun j => (Array.range (1 <<< j)).map (localCoord j)
  (Array.range 32768).map fun i =>
    m[1]![parentMask i 1]! ||| m[2]![parentMask i 2]! |||
      m[3]![parentMask i 3]! ||| m[4]![parentMask i 4]! ||| m[5]![parentMask i 5]!
def gen (ts : Array (Array (Array Mask))) : Std.HashSet Mask :=
  let cs := canonical
  ts.foldl (fun acc t => cs.foldl (fun a x => a.insert (move t x)) acc)
    (Std.HashSet.emptyWithCapacity 1067825)
def centers : Array Mask := (subs.zipIdx.filter (fun (s,_) =>
  ((s &&& (s-1)) &&& ((s &&& (s-1))-1)) == 0)).map (fun (_,j) => full ^^^ singleton j)

structure Cert where
  a : Mask
  b : Mask
  w : List (Mask × Int)
deriving Inhabited

def parseCert (s : String) : Option Cert := do
  let sa :: sb :: ws := (s.splitOn " ") | none
  let a ← sa.toNat?
  let b ← sb.toNat?
  let w ← ws.mapM fun t => do
    let [i,w] := t.splitOn ":" | none
    let i ← i.toNat?
    if i ≥ 57 then none else
      let y ← w.toInt?
      some (singleton i,y)
  if a > full.toNat || b > full.toNat then none else
    some ⟨a.toUInt64,b.toUInt64,w⟩
def parsePath (s : String) : Option (Mask × Mask × Mask) := do
  let [a,b,c] := s.splitOn " " | none
  let ai ← a.toNat?
  let bi ← b.toNat?
  let ci ← c.toNat?
  if ai > full.toNat || bi > full.toNat || ci > full.toNat then none
  else some (ai.toUInt64,bi.toUInt64,ci.toUInt64)
def parse {A : Type} (f : String → Option A) (s : String) : Option (Array A) :=
  ((s.splitOn "\n").filter (· != "")).toArray.mapM f

def hubCerts := parse parseCert (include_str "hub-edges.txt")
def nearCerts := parse parseCert (include_str "near-edges.txt")
def farCerts := parse parseCert (include_str "far-edges.txt")
def paths := parse parsePath (include_str "far-paths.txt")

def score (k : Cert) (d : Mask) : Int :=
  k.w.foldl (fun t (b,v) => if d &&& b != 0 then t+v else t) 0
def good (s : Std.HashSet Mask) (vs : Array Mask) (k : Cert) : Bool :=
  let gap := ~~~(k.a ^^^ k.b)
  s.contains k.a && s.contains k.b && k.a != k.b && score k (k.a ^^^ k.b) == 0 &&
    vs.all (fun x =>
      ((x ^^^ k.a) &&& gap != 0) || x == k.a || x == k.b || score k (x ^^^ k.a) < 0)

/-- Index the generated vertices by their 15 size-two coordinates. -/
def pairCoords : Array Mask := ((subs.zipIdx).filter (fun (s,_) =>
  ((s &&& (s-1)) &&& ((s &&& (s-1))-1)) == 0)).map fun (_,j) => singleton j
def skeleton (x : Mask) : Mask := x &&& (pairCoords.foldl (· ||| ·) 0)
def indexFast (vs : Array Mask) : Std.HashMap Mask (Array Mask) :=
  vs.foldl (fun h a =>
    let k := skeleton a
    h.insert k ((h.getD k #[]).push a)) (Std.HashMap.emptyWithCapacity 32768)

/-- Enumerate every subset of the free skeleton bits, starting from all free bits. -/
def allSubmasks (check : Mask → Bool) (free part : Mask) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    check part && (part == 0 || allSubmasks check free ((part-1) &&& free) fuel)

def goodFast (s : Std.HashSet Mask) (ix : Std.HashMap Mask (Array Mask)) (k : Cert) : Bool :=
  let gap := ~~~(k.a ^^^ k.b)
  let a := skeleton k.a
  let free := a ^^^ skeleton k.b
  let fixed := a &&& gap
  s.contains k.a && s.contains k.b && k.a != k.b && score k (k.a ^^^ k.b) == 0 &&
    allSubmasks (fun part => (ix.getD (fixed ||| part) #[]).all (fun x =>
          ((x ^^^ k.a) &&& gap != 0) || x == k.a || x == k.b || score k (x ^^^ k.a) < 0))
      free free 32768

abbrev EdgeSet := Std.HashSet (Mask × Mask)
def insertEdge (s : EdgeSet) (a b : Mask) : EdgeSet := s.insert (a,b)
def relNear (ts : Array (Array (Array Mask))) (ons : Array Cert) : EdgeSet :=
  ons.foldl (fun s w => ts.foldl (fun a p => insertEdge a (move p w.a) (move p w.b)) s)
    (Std.HashSet.emptyWithCapacity 1000000)

def hubSupport (hs : Array Mask) : Nat :=
  hs.foldl (fun s k => s ||| (subs.find? (fun j => k == full ^^^ singleton (subindex j))).getD 0) 0

def isolateClique : Mask := 67108863
def ordinary (hs : Array Mask) : Bool := hs.size ≥ 8 && hubSupport hs == 63
def starHubs (hs : Array Mask) : Bool :=
  (subs.zipIdx.filter (fun (s,_) =>
    s.testBit 5 && ((s &&& (s-1)) &&& ((s &&& (s-1))-1)) == 0)).all
    (fun (_,j) => hs.contains (full ^^^ singleton j))

def cutOK : Bool := Id.run do
  let some hc := hubCerts | return false
  let some nc := nearCerts | return false
  let some fc := farCerts | return false
  let vs := gen tables
  let va := indexFast vs.toArray
  return vs.size == 1067825 && hc.all (goodFast vs va) && nc.all (goodFast vs va) && fc.all (goodFast vs va)

def routeOK : Bool := Id.run do
  let some hc := hubCerts | return false
  let some nc := nearCerts | return false
  let some fc := farCerts | return false
  let some ps := paths | return false
  let ts := tables
  let vs := gen ts
  let he := hc.foldl (fun s k => insertEdge (insertEdge s k.a k.b) k.b k.a) ({} : EdgeSet)
  let ne := relNear ts nc
  let fe := fc.foldl (fun s k => insertEdge s k.a k.b) ({} : EdgeSet)
  if !(centers.size == 15 && centers.all (fun a => centers.all (fun b => a == b || he.contains (a,b)))) then return false
  if !nc.all (fun w => centers.contains w.b) then return false
  if !ps.all (fun (a,b,c) => centers.contains c && fe.contains (a,b) && ne.contains (b,c)) then return false
  let ph : Std.HashMap Mask (Array Mask) := ps.foldl (fun s (a,_,c) =>
    let hs := s.getD a #[]
    s.insert a (if hs.contains c then hs else hs.push c)) {}
  if !(ph.toArray.all (fun (a,hs) =>
    if a == 0 then hs.size ≥ 1 else if a == isolateClique then starHubs hs else ordinary hs)) then
    return false
  if !((ph.getD 0 #[]).size ≥ 1 && (ph.getD isolateClique #[]).size ≥ 5) then return false
  let h0 := (ph.getD 0 #[])[0]!
  if !centers.all (fun h => ts.any (fun p => move p h0 == h && move p 0 == 0)) then return false
  let reps := (nc.map Cert.a) ++ ph.toArray.map Prod.fst ++ #[centers[0]!]
  let cov := reps.foldl (fun s a => ts.foldl (fun ss p => ss.insert (move p a)) s)
    (Std.HashSet.emptyWithCapacity 1067825)
  return reps.size == 2201 && cov.size == vs.size && vs.toArray.all cov.contains &&
    ts.all (fun p => centers.all (fun h => centers.contains (move p h)))

