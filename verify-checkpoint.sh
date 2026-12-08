#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
SRC="$PWD"
BUILD="$(mktemp -d)"
trap 'rm -rf "$BUILD"' EXIT
export LEAN_PATH="$BUILD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lean -E warning -c "$BUILD/CoreDefs.c" -o "$BUILD/CoreDefs.olean" "$SRC/CoreDefs.lean"
leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$BUILD/libCoreDefs.so" "$BUILD/CoreDefs.c"
lean --plugin="$BUILD/libCoreDefs.so" -E warning -o "$BUILD/CoreChecked.olean" "$SRC/CoreChecked.lean"
lean -E warning -c "$BUILD/IndexedCuts.c" -o "$BUILD/IndexedCuts.olean" "$SRC/IndexedCuts.lean"
leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$BUILD/libIndexedCuts.so" "$BUILD/CoreDefs.c" "$BUILD/IndexedCuts.c"
lean --plugin="$BUILD/libIndexedCuts.so" -E warning -o "$BUILD/IndexedChecked.olean" "$SRC/IndexedChecked.lean"
for mod in Canonical PackBridge MaskLogic PermutationTable SubsetRelabel ByteMove PermInverse GenBridge IndexedSound FiniteCertificate; do
  lean -E warning -o "$BUILD/$mod.olean" "$SRC/$mod.lean"
done
# Check all generated masks have zero bits above the 57 model coordinates.
lean -E warning -c "$BUILD/MaskLogic.c" "$SRC/MaskLogic.lean"
lean -E warning -c "$BUILD/HighDefs.c" -o "$BUILD/HighDefs.olean" "$SRC/HighDefs.lean"
leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$BUILD/libHighDefs.so" \
  "$BUILD/CoreDefs.c" "$BUILD/MaskLogic.c" "$BUILD/HighDefs.c"
lean --plugin="$BUILD/libHighDefs.so" -E warning -o "$BUILD/HighChecked.olean" "$SRC/HighChecked.lean"
lean -E warning -o "$BUILD/Agreement57.olean" "$SRC/Agreement57.lean"
if [[ "${1:-}" == "--mathlib" ]]; then
  lean -E warning -o "$BUILD/RankBridge.olean" "$SRC/RankBridge.lean"
  lean -E warning -o "$BUILD/AbstractRepresentation.olean" "$SRC/AbstractRepresentation.lean"
  lean -E warning -o "$BUILD/PackedRepresentation.olean" "$SRC/PackedRepresentation.lean"
  lean -E warning -o "$BUILD/GeneratedDAG.olean" "$SRC/GeneratedDAG.lean"
  for mod in Geometry GenericCut GeoScore HubLemma; do
    lean -E warning -o "$BUILD/$mod.olean" "$SRC/$mod.lean"
  done
  lean -E warning -c "$BUILD/WeightShape.c" -o "$BUILD/WeightShape.olean" "$SRC/WeightShape.lean"
  leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$BUILD/libWeightShape.so" "$BUILD/CoreDefs.c" "$BUILD/WeightShape.c"
  lean --plugin="$BUILD/libWeightShape.so" -E warning -o "$BUILD/GeoEdge.olean" "$SRC/GeoEdge.lean"
  for mod in GeoRelabel EdgeIndex HubEdgeIndex; do
    lean -E warning -o "$BUILD/$mod.olean" "$SRC/$mod.lean"
  done
  lean -E warning -c "$BUILD/RouteData.c" -o "$BUILD/RouteData.olean" "$SRC/RouteData.lean"
  leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$BUILD/libRouteData.so" "$BUILD/CoreDefs.c" "$BUILD/RouteData.c"
  lean --plugin="$BUILD/libRouteData.so" -E warning -o "$BUILD/RouteDataChecked.olean" "$SRC/RouteDataChecked.lean"
  lean -E warning -o "$BUILD/RouteWitness.olean" "$SRC/RouteWitness.lean"

  lean -E warning -c "$BUILD/HubData.c" -o "$BUILD/HubData.olean" "$SRC/HubData.lean"
  leanc -O3 -DLEAN_EXPORTING -fPIC -shared -o "$BUILD/libHubData.so" "$BUILD/CoreDefs.c" "$BUILD/RouteData.c" "$BUILD/HubData.c"
  lean --plugin="$BUILD/libHubData.so" -E warning -o "$BUILD/HubDataChecked.olean" "$SRC/HubDataChecked.lean"
  for mod in HubRoutes FourSteps VertexProof; do
    lean -E warning -o "$BUILD/$mod.olean" "$SRC/$mod.lean"
  done

fi
