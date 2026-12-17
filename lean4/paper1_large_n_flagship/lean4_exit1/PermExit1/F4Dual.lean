module

public import PermExit1.F4Frame

set_option maxHeartbeats 500000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def pairVal (x y : Cell n → K) (q : Op K n 2) :=
  constantCoeff (act q.val ((linear K n x).val * (linear K n y).val))

theorem pairVal_eq (P : Parent K n) (q : Op K n 2) {b c : Fin n} (bc : b ≠ c) :
    pairVal (P b) (P c) q = slotMap P q.val {b,c} := by
  simp [slotMap_apply,subprod,pairVal,bc]

theorem pairVal_scale (x y : Cell n → K) (q : Op K n 2) (r t : K) :
    pairVal (r • x) (t • y) q = (r*t) * pairVal x y q := by
  simp only [pairVal,map_smul,Submodule.coe_smul_of_tower,smul_mul_assoc,mul_smul_comm,
    constantCoeff_smul,smul_eq_mul,mul_assoc]
  ring

variable [CharZero K]

theorem compare_read (P Q : Parent K n) (n3 : 3 ≤ n) (o : Bool) (a : Fin n)
    (hp : LinearIndependent K P) (hq : LinearIndependent K Q)
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (he : ∀ x, row P o a (e x) = x)
    (same : ∀ q ∈ J_phys K n (by omega), act q.val (term P).val = 0 ↔ act q.val (term Q).val = 0)
    (π : Equiv.Perm (Fin n)) (r : Fin n → Kˣ)
    (hr : ∀ x b, row Q o a x (π b) = (r b : K) * row P o a x b)
    (q : Op K n 2) (hq' : q ∈ J_phys K n (by omega)) (b c : Fin n) (bc : b ≠ c) :
    slotMap Q q.val {π b,π c} = ((r b : K)*(r c : K)) * slotMap P q.val {b,c} := by
  have hn : 2 ≤ n := by omega
  let v := fun i => e (Pi.single i 1)
  let w := fun i j => slotMap P q.val {i,j} / 2
  let u := ∑ i, ∑ j, w i j • quad o a (v i) (v j)
  have hu : u ∈ J_phys K n hn := Submodule.sum_mem _ fun _ _ =>
    Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (quad_mem hn _ _ _ _)
  have read (R : Parent K n) (l m : Fin n) (lm : l ≠ m) (x y : K)
      (i j : Fin n) (hl : ∀ t, row R o a (v t) l = x * (Pi.single t (1 : K) : Fin n → K) i)
      (hm : ∀ t, row R o a (v t) m = y * (Pi.single t (1 : K) : Fin n → K) j) :
      slotMap R u.val {l,m} = (x*y)*slotMap P q.val {i,j} := by
    simp only [u,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,quad_read _ _ _ _ _ lm,hl,hm]
    simp [Pi.single_apply,mul_add,sum_add_distrib,w,show ({j,i} : Finset (Fin n)) = {i,j}
      from pair_comm _ _]
    ring
  have hpq : act (q-u).val (term P).val = 0 := by
    rw [pair_zero _ hn hp]
    intro i j ij
    rw [Submodule.coe_sub,map_sub,Pi.sub_apply,read P i j ij 1 1 i j
      (by simp [v,he]) (by simp [v,he])]
    simp
  have hh := (pair_zero _ hn hq _).mp ((same _ (Submodule.sub_mem _ hq' hu)).mp hpq)
    _ _ (π.injective.ne bc)
  rw [Submodule.coe_sub,map_sub,Pi.sub_apply,sub_eq_zero] at hh
  exact hh.trans (read Q _ _ (π.injective.ne bc) _ _ b c (by simp [hr,v,he]) (by simp [hr,v,he]))

structure Alignment (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι) where
  ref : D
  o : Bool
  a : Fin n
  u : F4_T.T.FrameBasis K n
  π : D → Equiv.Perm (Fin n)
  r : D → Fin n → Kˣ
  basis : ∀ b j, u b j = L ref b (pos o a j)
  inv : Function.Injective (row (L ref) o a)
  axis : ∀ (i : D) b j, L i (π i b) (pos o a j) = (r i b : K) * u b j
  readings : ∀ (i : D) b c, b ≠ c → ∀ q ∈ J_phys K n (by omega),
    pairVal (L i (π i b)) (L i (π i c)) q =
    ((r i b : K)*(r i c : K)) * pairVal (L ref b) (L ref c) q

def Alignment.slot {L : ι → Parent K n} {n3 : 3 ≤ n} {D : Finset ι}
    (A : Alignment L n3 D) (i : D) (b : Fin n) := (A.r i b : K)⁻¹ • L i (A.π i b)

omit [CharZero K] in
theorem Alignment.tracked {L : ι → Parent K n} {n3 : 3 ≤ n} {D : Finset ι}
    (A : Alignment L n3 D) (i : D) :
    term (L i) = (∏ b, (A.r i b : K)) • term (A.slot i) := by
  apply Subtype.ext
  rw [term_apply,← Equiv.prod_comp (A.π i) (fun j => (linear K n (L i j)).val),
    Submodule.coe_smul_of_tower,term_apply,← prod_smul]
  refine prod_congr rfl fun b _ => ?_
  simp [Alignment.slot,smul_inv_smul₀]

omit [CharZero K] in
theorem Alignment.equal {L : ι → Parent K n} {n3 : 3 ≤ n} {D : Finset ι}
    (A : Alignment L n3 D) (i k : D) {b c : Fin n} (bc : b ≠ c)
    {q : Op K n 2} (hq : q ∈ J_phys K n (by omega)) :
    pairVal (A.slot i b) (A.slot i c) q = pairVal (A.slot k b) (A.slot k c) q := by
  have he (i : D) : pairVal (A.slot i b) (A.slot i c) q = pairVal (L A.ref b) (L A.ref c) q := by
    rw [Alignment.slot,Alignment.slot,pairVal_scale,A.readings i b c bc q hq,← mul_inv,
      inv_mul_cancel_left₀ (by simp)]
  rw [he,he]

end PermExit1.F4_0

namespace PermExit1.F4_T.T
open PermExit1.F4_0
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ι : Type*}

theorem alignment_exists (L : ι → Parent K n) (n3 : 3 ≤ n) (nz : ∀ i t, L i t ≠ 0)
    (D : Finset ι) (full : Full L n3 D) (same : Same L n3 D) (sp : Span L n3 D) :
    Nonempty (Alignment L n3 D) := by
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨i,hi,_⟩ := span_entry L n3 D sp (z,z)
  let r : D := ⟨i,hi⟩
  obtain ⟨o,a,ha⟩ := active_exists L n3 D nz sp same
  have hin := row_iso L n3 D full sp same o a ha
  obtain ⟨u,hu⟩ := row_basis n3 _ _ _ (hin r)
  let e := (LinearEquiv.ofInjectiveEndo _ (hin r)).symm
  have he (x) : row (L r) o a (e x) = x := e.symm_apply_apply x
  choose π d hd using fun k : D => row_match (L r) (L k) n3 o a (full r r.property).1
    (full k k.property).1 (hin k) e he (same r r.property k k.property)
  refine ⟨⟨r,o,a,u,π,d,hu,hin r,?_,?_⟩⟩
  · intro k b j
    rw [hu,← row_single (L k),← row_single (L r),hd]
  · intro k b c bc q hq
    rw [pairVal_eq _ _ ((π k).injective.ne bc),pairVal_eq _ _ bc]
    exact compare_read _ _ n3 o a (full r r.property).1 (full k k.property).1 e he
      (same r r.property k k.property) _ _ (hd k) q hq b c bc

theorem rowDual (L : ι → Parent K n) (n3 : 3 ≤ n) (nz : ∀ i t, L i t ≠ 0)
    (D : Finset ι) (full : Full L n3 D) (same : Same L n3 D) (sp : Span L n3 D) :
    ∃ A : Alignment L n3 D, (∀ i : D, term (L i) =
      (∏ b, (A.r i b : K)) • term (A.slot i)) ∧
      ∀ (i k : D) (q : Op K n 2), q ∈ J_phys K n (by omega) →
        phi (A.slot i) 2 (by omega) q = phi (A.slot k) 2 (by omega) q := by
  obtain ⟨A⟩ := alignment_exists L n3 nz D full same sp
  refine ⟨A,A.tracked,fun i k q hq => ?_⟩
  funext S
  obtain ⟨b,c,bc,he⟩ := Finset.card_eq_two.mp S.property
  change slotMap (A.slot i) q.val S.val = slotMap (A.slot k) q.val S.val
  rw [he,← pairVal_eq _ q bc,← pairVal_eq _ q bc]
  exact A.equal i k bc hq

end PermExit1.F4_T.T
