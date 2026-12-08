import CoreDefs
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace CIM24

/-- A replay that scans every skeleton bucket, without submask traversal. -/
def goodIndexed (s : Std.HashSet Mask) (ix : Array (Mask × Array Mask)) (k : Cert) : Bool :=
  let gap := ~~~(k.a ^^^ k.b)
  s.contains k.a && s.contains k.b && k.a != k.b && score k (k.a ^^^ k.b) == 0 &&
    ix.all (fun (key, vs) =>
      ((key ^^^ skeleton k.a) &&& gap != 0) ||
        vs.all (fun x =>
          ((x ^^^ k.a) &&& gap != 0) || x == k.a || x == k.b || score k (x ^^^ k.a) < 0))

def cutIndexedOK : Bool := Id.run do
  let some hc := hubCerts | return false
  let some nc := nearCerts | return false
  let some fc := farCerts | return false
  let vs := gen tables
  let buckets := (indexFast vs.toArray).toArray
  return vs.size == 1067825 && hc.all (goodIndexed vs buckets) &&
    nc.all (goodIndexed vs buckets) && fc.all (goodIndexed vs buckets)

end CIM24
