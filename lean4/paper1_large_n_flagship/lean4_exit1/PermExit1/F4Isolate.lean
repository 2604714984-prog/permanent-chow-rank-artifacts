module

public import PermExit1.F4Slice

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_W
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable {L : ι → Parent K n} {D H B : Finset ι} {i k : ι} {n3 : 3 ≤ n}

theorem pred_iff (π : IndexOrder ι) (i k : ι) :
    i ∈ predSet π k ↔ (π.enum.symm i).val < (π.enum.symm k).val := by
  classical
  simp only [predSet,IndexOrder.before,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,rfl⟩;rw [Equiv.symm_apply_apply];exact ha
  · intro h; exact ⟨_,h,π.enum.apply_symm_apply _⟩

theorem split_order {π : IndexOrder ι} (h : Ordered π D H B) (i) :
    (i ∈ D ∨ i ∈ H ∨ i ∈ B) ∧ (i ∈ H → D ⊆ predSet π i ∧ i ∉ B) := by
  obtain ⟨a,b,_,_,part⟩ := h
  have hp (j : ι) := part (π.enum.symm j)
  simp only [Equiv.apply_symm_apply] at hp
  constructor
  · rw [(hp i).1,(hp i).2.1,(hp i).2.2];omega
  · intro hi
    rw [(hp i).2.1] at hi
    refine ⟨fun j hj => (pred_iff _ _ _).mpr (lt_of_lt_of_le ((hp j).1.mp hj) hi.1),
      fun hb => (not_le.mpr hi.2) ((hp i).2.2.mp hb)⟩

variable [CharZero K]
theorem phi_zero {P : Parent K n} {j : ℕ} {hj : j ≤ n} {a : Op K n j}
    (ha : phi P j hj a = 0) : a ∈ Ann (term P) j hj := by
  rw [mem_Ann,act_slice P hj,ha];simp

theorem max_read (hn : 2 ≤ n) (p) (hp : p ≤ n)
    (h : vInc L hn D i p hp = n.choose p) :
    n.choose p ≤ Htrue (L i) p hp ∧
    Function.Surjective ((phi (L i) p hp).domRestrict (IF L D p hp)) := by
  have eq : vInc L hn D i p hp = finrank K (range ((read (L i) p hp).domRestrict (IF L D p hp))) := by
    unfold vInc Vij
    rw [ordinary_ker];rfl
  rw [eq] at h
  constructor
  · rw [← h];exact Submodule.finrank_le _
  · apply range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have a := restrict_rank_add (read (L i) p hp) (IF L D p hp)
    unfold rk at a
    rw [h,read_ker] at a
    have b := restrict_rank_add (phi (L i) p hp) (IF L D p hp)
    have c := Submodule.finrank_mono (inf_le_inf_left (IF L D p hp)
      (show ker (phi (L i) p hp) ≤ Ann (term (L i)) p hp from fun _ ha => phi_zero ha))
    apply le_antisymm (Submodule.finrank_le _)
    rw [layer_finrank]
    unfold rk at b
    omega

variable [Fintype ι] {w : ι → K} (ord : WOrder w L n3 D H B)

theorem assign_high (x : ι → Layer K (Fin n) ord.sizes.p) :
    ∃ a ∈ IF L D ord.sizes.p ord.sizes.pn,
      ∀ i ∈ H, phi (L i) ord.sizes.p ord.sizes.pn a = x i := by
  classical
  let e := ord.sizes
  let π := ord.enum
  have aux (m : ℕ) : ∃ a ∈ IF L D e.p e.pn, ∀ i ∈ H, (π.enum.symm i).val < m →
      phi (L i) e.p e.pn a = x i := by
    induction m with
    | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ m ih =>
      obtain ⟨a,ha,hx⟩ := ih
      by_cases ex : ∃ i ∈ H, (π.enum.symm i).val = m
      · obtain ⟨i,hi,rfl⟩ := ex
        obtain ⟨b,hb⟩ := (max_read _ _ _ (ord.high i hi)).2 (phi (L i) e.p e.pn a - x i)
        have hD := (split_order ord.partition i).2 hi |>.1
        refine ⟨a-b.val, Submodule.sub_mem _ ha (if_anti L D _ _ hD b.property),?_⟩
        intro k hk hle
        rw [map_sub]
        rcases (Nat.lt_succ_iff.mp hle).eq_or_lt with he|hl
        · have hki := π.enum.symm.injective (Fin.ext he)
          subst k
          change phi (L i) e.p e.pn b.val = phi (L i) e.p e.pn a - x i at hb
          rw [hb,sub_sub_cancel]
        · have hpred := (pred_iff π k i).mpr hl
          have hzero : phi (L k) e.p e.pn b.val = 0 := by
            have hk0 := (mem_IF L _ _ _ _).mp b.property k hpred
            have hin : b.val ∈ ker (read (L k) e.p e.pn) := by
              rw [read_ker,mem_Ann]; exact hk0
            have hz : inner (L k) e.p e.pn = ⊥ := by
              have hh := (max_read _ _ _ (ord.high k hk)).1
              have he := Htrue_add_inner (L k) e.p e.pn
              have hs := Submodule.finrank_le (Phi (L k) e.p e.pn)
              rw [layer_finrank] at hs
              apply Submodule.finrank_eq_zero.mp
              change n.choose e.p ≤ Htrue (L k) e.p e.pn at hh
              omega
            rw [read,mem_ker,comp_apply,← mem_ker,Submodule.ker_mkQ] at hin
            change phi (L k) e.p e.pn b.val ∈ inner (L k) e.p e.pn at hin
            rwa [hz,Submodule.mem_bot] at hin
          rw [hzero,sub_zero,hx k hk hl]
      · exact ⟨a,ha,fun i hi lt => hx i hi (lt_of_le_of_ne (Nat.lt_succ_iff.mp lt)
          fun he => ex ⟨i,hi,he⟩)⟩
  obtain ⟨a,ha,hx⟩ := aux π.m
  exact ⟨a,ha,fun i hi => hx i hi (π.enum.symm i).isLt⟩

open scoped Classical in
def rest (D H : Finset ι) (i : ι) := D ∪ H.erase i

def Isolator (i : ι) (A : Sub (Fin n) ord.sizes.l) (a : Op K n ord.sizes.p) :=
  a ∈ IF L (rest D H i) ord.sizes.p ord.sizes.pn ⊓ IP K n ord.sizes.p ord.sizes.pn ∧
    act a.val (term (L i)).val = (subprod (L i) A.val).val

theorem W.isolate (hi : i ∈ H) :
    IndependentUpTo (L i) (ord.sizes.l + 1) ∧
    ∀ A : Sub (Fin n) ord.sizes.l, ∃ a, Isolator ord i A a := by
  classical
  let e := ord.sizes
  have hr := (max_read _ _ _ (ord.high i hi)).1
  refine ⟨local_indep (L i) _ (rank_top _ _ hr) e.dual (le_trans (by decide) e.p2),?_⟩
  intro A
  let S : Sub (Fin n) e.p := ⟨A.valᶜ,by
    rw [card_compl,Fintype.card_fin,A.property]; have := ord.sizes.dual;unfold e;omega⟩
  obtain ⟨a,ha,hx⟩ := assign_high ord (fun k => if k = i then Pi.single S 1 else 0)
  refine ⟨a,⟨?_,(loss_zero L _ D _ _).mp ord.hit ha⟩,single_slice _ e.dual e.pn A a ?_⟩
  · apply (mem_IF L (rest D H i) _ _ a).mpr
    intro k hk
    rcases mem_union.mp hk with hd|hh
    · exact (mem_IF _ _ _ _ _).mp ha k hd
    obtain ⟨ne,hm⟩ := mem_erase.mp hh
    exact (mem_Ann _ e.pn _).mp (phi_zero ((hx k hm).trans (ite_eq_right ne)))
  · exact (hx i hi).trans (ite_eq_left rfl)

end PermExit1.F4_W
