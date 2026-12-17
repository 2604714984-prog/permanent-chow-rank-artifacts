module

public import PermExit1P2.Node
public import PermExit1P2.Slices

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {m s : ℕ}

def away (K : Type u) [Field K] (s : ℕ) (i : Fin m) : Layer K m s →ₗ[K] Layer K m s :=
  LinearMap.id - wordProject K s i

def absentImage (Y : Space K m s) (i : Fin m) := Y.map (away K s i)
def purePresent (Y : Space K m s) (i : Fin m) := Y ⊓ LinearMap.ker (away K s i)

theorem absentSub (Y : Space K m s) (i : Fin m) : piece Y i false ≤ absentImage Y i := by
  intro y hy
  have h : y ∈ Y ∧ wordProject K s i y = 0 := hy
  exact mem_map.mpr ⟨y,h.1,by simp [away,h.2]⟩

theorem presentSub (Y : Space K m s) (i : Fin m) : purePresent Y i ≤ piece Y i true := by
  intro y hy
  have h : y ∈ Y ∧ away K s i y = 0 := hy
  exact mem_map.mpr ⟨y,h.1,(sub_eq_zero.mp h.2).symm⟩

theorem pureRank (Y : Space K m s) (i : Fin m) :
    dim (piece Y i true)-dim (purePresent Y i) = dim (absentImage Y i)-dim (piece Y i false) := by
  have g : dim (absentImage Y i)+dim (purePresent Y i) = dim Y := rankOfMap (away K s i) Y
  linarith [pieceSplit Y i]

theorem projectionSubadd (Y : Space K m s) (i k : Fin m) :
    dim (piece (piece Y i true) k true)+dim (piece (piece Y i false) k true) ≤
      dim (piece Y k true) := by
  let P := wordProject K s i
  let Q := wordProject K s k
  have h : ∀ y, Q (P y) = P (Q y) := by
    intro y
    funext S
    by_cases a : i ∈ S.val <;> by_cases b : k ∈ S.val <;> simp [P,Q,wordProject,a,b]
  have a : piece (piece Y i true) k true ≤ piece (piece Y k true) i true := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_map.mp (show z ∈ (Y.map P).map Q from hz)
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
    exact mem_map.mpr ⟨Q y,mem_map.mpr ⟨y,hy,rfl⟩,(h y).symm⟩
  have b : piece (piece Y i false) k true ≤ piece (piece Y k true) i false := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp (show z ∈ (Y ⊓ LinearMap.ker P).map Q from hz)
    have hy' : P y = 0 := hy.2
    exact ⟨mem_map.mpr ⟨y,hy.1,rfl⟩, LinearMap.mem_ker.mpr (by
      change P (Q y) = 0
      rw [← h,hy',map_zero])⟩
  exact (add_le_add (dim_mono a) (dim_mono b)).trans_eq (pieceSplit _ _)

def coords (Y : Space K m s) (D : Finset (Word m s)) :
    Y →ₗ[K] ({S // S ∈ D} → K) where
  toFun y w := y.val w.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem supportDim (Y : Space K m s) (D : Finset (Word m s))
    (h : ∀ y ∈ Y, ∀ S ∉ D, y S = 0) : dim Y ≤ D.card := by
  have g : Function.Injective (coords Y D) := by
    intro a b he
    apply Subtype.ext
    funext S
    by_cases e : S ∈ D
    · exact congrFun he ⟨S,e⟩
    · rw [h _ a.property _ e,h _ b.property _ e]
  have a := LinearMap.finrank_le_finrank_of_injective g
  rw [Module.finrank_pi,Fintype.card_coe] at a
  unfold dim
  exact_mod_cast a

theorem projectionDims (Y : Space K m s) (i : Fin m) :
    dim (piece Y i true) ≤ (m-1).choose (s-1) ∧
    dim (absentImage Y i) ≤ (m-1).choose s := by
  let D := univ.filter (fun S : Word m s => i ∈ S.val)
  let E := univ.filter (fun S : Word m s => i ∉ S.val)
  have h : dim (piece Y i true) ≤ D.card := by
    apply supportDim
    intro y hy S hS
    obtain ⟨x,_,rfl⟩ := mem_map.mp (show y ∈ Y.map (wordProject K s i) from hy)
    have hi : i ∉ S.val := by simpa [D] using hS
    simp [wordProject,hi]
  have g : dim (absentImage Y i) ≤ E.card := by
    apply supportDim
    intro y hy S hS
    obtain ⟨x,_,rfl⟩ := mem_map.mp (show y ∈ Y.map (away K s i) from hy)
    have hi : i ∈ S.val := by simpa [E] using hS
    simp [away,wordProject,hi]
  have d : D.card ≤ ((univ.erase i).powersetCard (s-1)).card := by
    apply card_le_card_of_injOn (fun S => S.val.erase i)
    · intro S hS
      have hi := (mem_filter.mp hS).2
      exact mem_powersetCard.mpr ⟨erase_subset_erase i (subset_univ _),
        by rw [card_erase_of_mem hi,S.property]⟩
    · intro S a T b he
      apply Subtype.ext
      exact (insert_erase (mem_filter.mp a).2).symm.trans
        ((congrArg (insert i) he).trans (insert_erase (mem_filter.mp b).2))
  have e : E.card ≤ ((univ.erase i).powersetCard s).card := by
    apply card_le_card_of_injOn (fun S => S.val)
    · intro S hS
      exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ _,(mem_filter.mp hS).2⟩,S.property⟩
    · exact fun _ _ _ _ he => Subtype.ext he
  rw [card_powersetCard,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at d e
  exact ⟨h.trans (by exact_mod_cast d),g.trans (by exact_mod_cast e)⟩

def nodeYes (Y : Space K m s) (i : Fin m) := dim (piece Y i true)/(m-1).choose (s-1)
def nodeNo (Y : Space K m s) (i : Fin m) := dim (piece Y i false)/(m-1).choose s
def nodeV (Y : Space K m s) (i : Fin m) := dim (absentImage Y i)/(m-1).choose s
def nodeP (Y : Space K m s) (i : Fin m) := dim (purePresent Y i)/(m-1).choose (s-1)

theorem nodeRange (Y : Space K m s) (i : Fin m) (lo : 0 < s) (hi : s < m) :
    0 ≤ nodeP Y i ∧ nodeP Y i ≤ nodeYes Y i ∧ nodeYes Y i ≤ 1 ∧
    0 ≤ nodeNo Y i ∧ nodeNo Y i ≤ nodeV Y i ∧ nodeV Y i ≤ 1 := by
  obtain ⟨a,b⟩ := projectionDims Y i
  unfold nodeP nodeYes nodeNo nodeV
  exact ⟨by unfold dim; positivity, div_le_div_of_nonneg_right (dim_mono (presentSub Y i)) (by positivity),
    (div_le_one (by exact_mod_cast Nat.choose_pos (by omega : s-1 ≤ m-1))).mpr a,
    by unfold dim; positivity, div_le_div_of_nonneg_right (dim_mono (absentSub Y i)) (by positivity),
    (div_le_one (by exact_mod_cast Nat.choose_pos (by omega : s ≤ m-1))).mpr b⟩

theorem nodeBalance (Y : Space K m s) (i : Fin m) (lo : 0 < s) (hi : s < m) :
    nodeYes Y i-(nodeV Y i-nodeNo Y i)*(1-(s:ℝ)/m)/(s/(m:ℝ)) = nodeP Y i := by
  have e := splitWeight m s lo hi (dim (piece Y i true)) (dim (piece Y i false))
  have f := splitWeight m s lo hi (dim (purePresent Y i)) (dim (absentImage Y i))
  rw [pieceSplit] at e
  rw [add_comm (dim (purePresent Y i)),show dim (absentImage Y i)+dim (purePresent Y i) = dim Y
    from rankOfMap _ _] at f
  have g := e.trans f.symm
  change mixMean ((s:ℝ)/m) (nodeYes Y i) (nodeNo Y i) =
    mixMean ((s:ℝ)/m) (nodeP Y i) (nodeV Y i) at g
  have hm : 0 < m := by omega
  unfold mixMean at g
  rw [sub_eq_iff_eq_add',eq_comm,← eq_sub_iff_add_eq,div_eq_iff (by positivity : (s:ℝ)/m ≠ 0)]
  linarith

def projectionPotential (Y : Space K m s) (k : Fin m) :=
  dim (piece Y k true)/m.choose s - s/(m:ℝ)*density Y

def nextPotential (Y : Space K m s) (i k : Fin m) (a : Bool) :=
  let u := if a then s-1 else s
  let N : ℝ := (m-1).choose u
  dim (piece (piece Y i a) k true)/N - u/((m-1:ℕ):ℝ)*(dim (piece Y i a)/N)

theorem physicalPotential (Y : Space K m s) (i k : Fin m) (lo : 0 < s) (hi : s < m) :
    mixMean ((s:ℝ)/m) (nextPotential Y i k true) (nextPotential Y i k false) ≤
      projectionPotential Y k+((s:ℝ)/m*(1-s/(m:ℝ))*(nodeYes Y i-nodeNo Y i))/(m-1) := by
  have g := splitWeight m s lo hi (dim (piece (piece Y i true) k true))
    (dim (piece (piece Y i false) k true))
  have h := g.trans_le (div_le_div_of_nonneg_right (projectionSubadd Y i k) (by positivity))
  have a := skippedPotential (by exact_mod_cast (show 1 < m by omega) : (1:ℝ) < m)
    (y₁:=nodeYes Y i) (y₀:=nodeNo Y i) h
  have e : mixMean ((s:ℝ)/m) (nodeYes Y i) (nodeNo Y i) = density Y := by
    unfold nodeYes nodeNo density
    rw [splitWeight m s lo hi,pieceSplit]
  rw [e] at a
  simpa only [projectionPotential,nextPotential,ite_true,Bool.false_eq_true,ite_false,
    Nat.cast_sub lo,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,nodeYes,nodeNo] using a
