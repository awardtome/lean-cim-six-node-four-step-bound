import CoreDefs
namespace CIM24
def HCs : Array Cert := hubCerts.getD #[]
def NCs : Array Cert := nearCerts.getD #[]
def FCs : Array Cert := farCerts.getD #[]
def Ps : Array (UInt64 × UInt64 × UInt64) := paths.getD #[]

/-- Same certificate data as routeOK, with the coverage part separated for proof extraction. -/
def sources : Array UInt64 := ((NCs.map Cert.a) ++ Ps.map Prod.fst).push centers[0]!

def paint (rs : Array UInt64) (ts : Array (Array (Array UInt64))) : Std.HashSet UInt64 :=
  rs.foldl (fun s a => ts.foldl (fun ss p => ss.insert (move p a)) s)
    (Std.HashSet.emptyWithCapacity 1067825)

def coverCheck : Bool := (gen tables).toArray.all (paint sources tables).contains

def insideCheck : Bool :=
  NCs.all (fun k => centers.contains k.b) &&
    centers.contains centers[0]! &&
    ((gen tables).contains centers[0]!)

def pathIndexCheck : Bool :=
  let ne := relNear tables NCs
  let fe := FCs.foldl (fun s k => insertEdge s k.a k.b) ({} : EdgeSet)
  Ps.all (fun (a,b,c) => centers.contains c && fe.contains (a,b) && ne.contains (b,c))

def dataLoads : Bool := hubCerts.isSome && nearCerts.isSome && farCerts.isSome && paths.isSome
end CIM24
