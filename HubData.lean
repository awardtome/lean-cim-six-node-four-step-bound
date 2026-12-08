import RouteData
namespace CIM24

def hubCheck : Bool :=
  let he : EdgeSet := HCs.foldl (fun s k => insertEdge (insertEdge s k.a k.b) k.b k.a) {}
  let v := gen tables
  centers.size == 15 &&
  centers.toList.eraseDups.length == 15 &&
  centers.all v.contains &&
  centers.all (fun a => centers.all (fun b => a == b || he.contains (a,b))) &&
  tables.all (fun t => centers.all (fun c => centers.contains (move t c)))

def isFrom (a : UInt64) (t : UInt64 × UInt64 × UInt64) := t.1 == a

def observedHubs (a : UInt64) : List UInt64 :=
  (Ps.toList.filter (isFrom a)).map fun e => e.2.2

def replayHubs (a : UInt64) : List UInt64 :=
  if a == 0 then centers.toList else observedHubs a

def farSources : List UInt64 := Ps.toList.map Prod.fst

def zeroHubCheck : Bool := match (observedHubs 0).head? with
  | none => false
  | some h => centers.all (fun c => tables.any (fun p => move p h == c && move p 0 == 0))

def maskFor (hs : List UInt64) (t : Array (Array UInt64)) : UInt64 :=
  (centers.zipIdx.toList).foldl (fun m (h,i) =>
    if hs.any (fun k => move t k == h) then m ||| singleton i else m) 0

def hubSetMasks : Std.HashSet UInt64 :=
  farSources.foldl (fun s a => tables.foldl (fun s t => s.insert (maskFor (replayHubs a) t)) s) {}

def hasSmallIntersection : Bool :=
  let masks := hubSetMasks.toArray
  let smaller := masks.filter (fun x => (List.range 15).countP (fun i => x.toNat.testBit i) < 8)
  smaller.all (fun x => masks.all (fun y => x &&& y != 0))

def allIntersections : Bool :=
  let ms := hubSetMasks.toArray
  ms.all (fun x => ms.all (fun y => x &&& y != 0))

end CIM24
