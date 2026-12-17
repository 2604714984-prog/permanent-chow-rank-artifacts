module
public import PermExit4.Sharpness

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K : Type*} [Field K] {n m : ℕ}
open Function

variable {Y I V : Type*} [Fintype I] [AddCommGroup V] [Module K V]
  {R : Subalgebra K (Y → K)}

theorem independence_patch {v : (Fin m → Y) → I → V}
    (h : ∀ i, Regular (powerRing R (Fin m)) (fun y => v y i))
    (o : Fin m → Y) (ho : LinearIndependent K (v o)) :
    Patch R {y | LinearIndependent K (v y)} := by
  let f := fun y => Fintype.linearCombination K (v y)
  have eq (y) : LinearIndependent K (v y) ↔ LinearMap.ker (f y) = ⊥ := by
    rw [Fintype.linearIndependent_iff, LinearMap.ker_eq_bot,injective_iff_map_eq_zero]
    simp only [f,Fintype.linearCombination_apply,funext_iff,Pi.zero_apply]
  obtain ⟨l,hl⟩ := (f o).exists_leftInverse_of_injective ((eq _).mp ho)
  let T := fun y => l.comp (f y)
  have hr (w : I → K) : Regular (powerRing R (Fin m)) (fun y => T y w) := by
    refine Regular.map (f := fun y => f y w) ?_ l
    simp only [f,Fintype.linearCombination_apply]
    exact regular_sum _ (f := fun i y => w i • v y i) fun i _ =>
      Regular.smul (g := fun _ => w i) ((powerRing R (Fin m)).algebraMap_mem _) (h i)
  refine ⟨_, regular_det hr, ⟨o,by simp [T,hl]⟩,fun y hy => (eq y).mpr ?_⟩
  exact LinearMap.ker_eq_bot.mpr (Injective.of_comp (g := f y) (f := l)
    ((T y).equivOfDetNeZero hy).injective)

theorem wrong_routes (hm : m < 2^n) :
    ∃ r : Fin m → Route (n+1), Injective r ∧ ∀ i, ¬Bijective (r i) := by
  let T := (univ : Finset (Finset (Fin n))).erase ∅
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (α := Fin m) (β := T) (by
    rw [Fintype.card_coe,show T = univ.erase ∅ from rfl,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_finset,Fintype.card_fin,Fintype.card_fin]
    omega)
  let r := fun i => Fin.cons (α := fun _ => Fin (n+1)) 0
    (fun j => if j ∈ (e i).val then 0 else j.succ)
  refine ⟨r,?_,?_⟩
  · intro i j he
    apply e.injective
    apply Subtype.ext
    ext k
    have h := congrFun he k.succ
    by_cases hi : k ∈ (e i).val <;> by_cases hj : k ∈ (e j).val <;>
      simp [r,hi,hj, (Fin.succ_ne_zero k).symm] at h ⊢
  · intro i hi
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp (e i).property).1
    exact Fin.succ_ne_zero j (hi.injective (by simp [r,hj]))

open MvPolynomial

theorem column_inj {r s : Route n}
    (h : degreeOf (cells (r,id)) = degreeOf (cells (s,id))) : r = s := by
  funext i
  obtain ⟨j,he⟩ := (support_degree _ _).mp (h ▸
    ((support_degree (cells (r,id)) (r i,i)).mpr ⟨i,rfl⟩) :
    degreeOf (cells (s,id)) (r i,i) ≠ 0)
  have e : j = i := congrArg Prod.snd he
  subst j
  exact (show s i = r i from congrArg Prod.fst he).symm

def basisSlots (K : Type*) [Field K] (r : Route n) : Slots K (Grid n) n :=
  fun j => Pi.single (r j,j) 1

theorem basis_independent (r : Route n) : LinearIndependent K (basisSlots K r) := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  have he := congrFun h (r i,i)
  have eq (x : Fin n) : r i = r x ∧ i = x ↔ i = x := by simp +contextual
  simpa [basisSlots,Pi.single_apply,eq] using he

theorem basis_coeff (s r : Route n) [DecidableEq (Route n)] :
    coefficients (ordinary (basisSlots K s)) (r,id) = if s = r then 1 else 0 := by
  have h : ordinary (basisSlots K s) = word K (cells (s,id)) := by
    simp [ordinary,form,basisSlots,Pi.single_apply,ite_smul,word,cells]
  rw [h,word_monomial,coefficients,coeff_monomial]
  by_cases e : s = r
  · subst s; simp
  · simp [e,show degreeOf (cells (s,id)) ≠ degreeOf (cells (r,id)) from fun h => e (column_inj h)]

theorem joined_basis (r : Fin m → Route n) (hr : Injective r) (hn : ∀ i, ¬Bijective (r i)) :
    LinearIndependent K (fun j : Option (Fin m) =>
      j.elim (permanent K n) (fun i => ordinary (basisSlots K (r i)))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g h j
  have e (s : Route n) := congrArg (fun p : MvPolynomial (Grid n) K =>
    p.coeff (degreeOf (cells (s,id)))) h
  have h0 (s : Route n) :
      g none * target K n (s,id) + ∑ i, g (some i) * (if r i = s then 1 else 0) = 0 := by
    rw [← physical_target]
    have he := e s
    simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_sum,
      coeff_smul,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,smul_eq_mul] at he
    simp_rw [← basis_coeff (K := K)]
    exact he
  have hz : g none = 0 := by
    have he (i) : r i ≠ id := fun e => hn i (by rw [e]; exact bijective_id)
    simpa [he,target,matching,bijective_id] using h0 id
  cases j with
  | none => exact hz
  | some j => simpa [hz,hr.eq_iff] using h0 (r j)


theorem regular_row (i : Fin n) :
    Regular (slotRing K (Grid n) n) (fun y => y i) := by
  intro l
  apply power_coord
  have e : ⇑l = fun a => ∑ j, a j * l (Pi.single j 1) := by
    funext a
    have ha : a = ∑ j, a j • (Pi.single j 1 : Grid n → K) := by
      ext; simp [Pi.single_apply]
    conv_lhs => rw [ha]
    simp
  rw [e]
  let S := powerRing (line K) (Grid n)
  convert S.sum_mem (t := univ) (f := fun j (a : Grid n → K) => a j * l (Pi.single j 1))
    (fun j _ => S.mul_mem (power_coord line_coord j) (S.algebraMap_mem (l (Pi.single j 1)))) using 1
  funext a; simp

def Positioned (K : Type*) [Field K] (read : Y → Slots K (Grid n) n)
    (φ : Y → MvPolynomial (Grid n) K) (y : Fin m → Y) :=
  (∀ i, LinearIndependent K (read (y i))) ∧ LinearIndependent K
    (fun j : Option (Fin m) => j.elim (permanent K n) (fun i => φ (y i)))

theorem position_patch [NoZeroDivisors R] [Nonempty Y] (ht : m < 2^n)
    (read : Y → Slots K (Grid (n+1)) (n+1))
    (φ : Y → MvPolynomial (Grid (n+1)) K)
    (hφ : Regular R φ) (hr : ∀ i, Regular R (fun y => read y i))
    (embed : Slots K (Grid (n+1)) (n+1) → Y)
    (hs : ∀ v, read (embed v) = v) (he : ∀ v, φ (embed v) = ordinary v) :
    Patch R {y : Fin m → Y | Positioned K read φ y} := by
  obtain ⟨r,hi,hn⟩ := wrong_routes ht
  let o := fun i => embed (basisSlots K (r i))
  have h1 (i : Fin m) : Patch R {y : Fin m → Y | LinearIndependent K (read (y i))} :=
    independence_patch (v := fun y => read (y i)) (fun j l => power_coord (hr j l) i) o
      (by unfold o; rw [hs]; exact basis_independent _)
  let v := fun (y : Fin m → Y) (j : Option (Fin m)) =>
    j.elim (permanent K (n+1)) (fun i => φ (y i))
  have h2 (j) : Regular (powerRing R (Fin m)) (fun y => v y j) := by
    cases j with
    | none => exact regular_const _
    | some i => exact fun l => power_coord (hφ l) i
  have ho : LinearIndependent K (v o) := by
    simpa only [v,o,he] using (joined_basis (K := K) r hi hn)
  convert patch_inter (patch_family h1 univ) (independence_patch (v := v) h2 o ho) using 1
  ext; simp [Positioned,v]

variable [CharZero K]

theorem general_ordinary (hm : 0 < m) (ht : m < 2^n)
    {U : Set (Fin m → Slots K (Grid (n+1)) (n+1))} (hu : Patch (slotRing K _ _) U) :
    Witness K ordinary (permanent K (n+1)) (U ∩ {y | Positioned K id ordinary y}) := by
  have := slot_domain (K := K) (σ := Grid (n+1)) (n := n+1)
  have := ordinary_finite (K := K) (σ := Grid (n+1)) (n := n+1)
  have hp := position_patch (K := K) ht id ordinary ordinary_regular regular_row id
    (fun _ => rfl) (fun _ => rfl)
  exact open_witness ordinary_regular hm
    (lifted_generated (Nat.succ_pos n) image_products.ge (permanent_generated K _) _)
      (patch_inter hu hp)

theorem general_weighted (hm : 0 < m) (ht : m < 2^n)
    {U : Set (Fin m → Kˣ × Slots K (Grid (n+1)) (n+1))} (hu : Patch (weightRing K _ _) U) :
    Witness K weighted (permanent K (n+1)) (U ∩ {y | Positioned K Prod.snd weighted y}) := by
  have := weight_domain (K := K) (σ := Grid (n+1)) (n := n+1)
  have := weighted_finite (K := K) (σ := Grid (n+1)) (n := n+1)
  have hp := position_patch (K := K) ht Prod.snd weighted weighted_regular
    (fun i l => ⟨fun y => (laurent K).algebraMap_mem (l (y i)),fun _ => regular_row i l⟩)
    (fun y => (1,y)) (fun _ => rfl) (fun y => by simp [weighted])
  refine open_witness weighted_regular hm
    (lifted_generated (Nat.succ_pos n) ?_ (permanent_generated K _) _) (patch_inter hu hp)
  rw [← image_products]
  rintro _ ⟨x,rfl⟩
  exact ⟨(1,x),by simp [weighted]⟩

end PermExit4

