import All134Basis27
namespace Later27
open OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverTail26 OddCoverTail26.OddCoverReserve
open OddCoverInteger OddCoverReplay25
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 40000
set_option Elab.async false
attribute [local irreducible] frame16 OddCoverTail26.index coefficient

def coords (s : ℕ) : List Direct.Cell :=
  (Local25.cells25 (560*s)).map fun z => (z,(frame16 s).block z)
def marks := (List.range 280).map decodeQ16

lemma fx_eq : Direct.fx = numX := by
  funext x u
  rcases u with _|_|u <;> rfl
lemma fy_eq : Direct.fy = numY := by
  funext x u
  cases u <;> rfl
lemma fast_weight (s l p u v : ℕ) (z : Grid) :
    Direct.weight (decodeV16 l) (decodeV16 p) u v (z,(frame16 s).block z) =
    flat s l p u v z := by
  simp only [Direct.weight,fx_eq,fy_eq,flat]

lemma fast_data {n : ℕ} (s l p u v : ℕ) (D : Direct.Cell → Fin n) :
    Direct.data D (coords s) (Direct.weight (decodeV16 l) (decodeV16 p) u v) =
    listBy (fun z => D (z,(frame16 s).block z)) (560*s) (flat s l p u v) := by
  simp only [Direct.data,coords,List.map_map,Function.comp_def,fast_weight,listBy]
  rfl

lemma max_data {n : ℕ} (g : ℕ) (W : vec) (D : Grid → Fin n) :
    (listBy D g W).foldr Nat.max 0 = topOn (List.finRange n) (totalBy D g W) := by
  rw [totalBy,cached_eq]
  rfl

lemma fast_sums (s l p u v : ℕ) :
    Direct.sums (coords s) (decodeV16 l) (decodeV16 p) u v =
      collect (560*s) (flat s l p u v) := by
  simp only [Direct.sums,fast_data,max_data,collect,show 560*s/560=s by omega]
  have ht : ((coords s).map (Direct.weight (decodeV16 l) (decodeV16 p) u v)).foldr Nat.max 0 =
      topOn (Local25.cells25 (560*s)) (flat s l p u v) := by
    simp only [coords,List.map_map,Function.comp_def,fast_weight,topOn]
  rw [ht]
  rfl

lemma fast_cost : Direct.cost = sixCost := by
  have hx : Direct.dx = denX := by funext x; rcases x with _|_|x <;> rfl
  have hy : Direct.dy = denY := by funext x; cases x <;> rfl
  unfold Direct.cost
  rw [hx,hy]
  rfl

def quick (x : Tile) :=
  let xs := coords x.1
  let l := decodeV16 x.2.1
  (List.range 140).all fun v => Direct.test xs l (decodeV16 v) marks (slot x.2.2 v)

theorem test_eq (s l p amt : ℕ) :
    Direct.test (coords s) (decodeV16 l) (decodeV16 p) marks amt = localCheck s l p amt := by
  have hh : Direct.sums (coords s) (decodeV16 l) (decodeV16 p) =
      (fun u v => collect (560*s) (flat s l p u v)) := funext fun u => funext (fast_sums s l p u)
  simp only [Direct.test,fast_cost,hh,marks,List.map_map,Function.comp_def,localCheck,skyline]

theorem quick_eq : quick = covered := by
  funext t
  simp only [quick,covered,test_eq]

end
end Later27
#print axioms Later27.quick_eq
