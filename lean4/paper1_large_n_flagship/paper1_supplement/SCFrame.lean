import PermExit1.F4Lines
import PermExit1.F4Transform

/-! Explicit row scaling in Lemma 58, and the local hypotheses and
arbitrary reference parent in Lemmas 59 and 60. -/
noncomputable section
namespace Paper1
open PermExit1 PermExit1.F4_0 PermExit1.F4_T.T PermExit1.F4_Chi Finset
universe u v
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v}
set_option maxHeartbeats 1600000

theorem signed_expansion (hn : 2 ≤ n) (d : Fin n → Kˣ) (o : Bool) :
    (∑ s : SigmaN n, ((∏ a, rowSign K s a) / ((G n : K) * ∏ a, (d a : K))) •
      signTerm s d o) = target K n := by
  have hd : (∏ a, (d a : K)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (d i).ne_zero
  have h := congrArg (twist (rotate o) (fun g => d g.1)) (glynn_sum K n (by omega))
  change twist _ _ (∑ s : SigmaN n, signWeight K s • base K s) = _ at h
  apply Subtype.ext
  rw [Submodule.coe_sum]
  apply (smul_right_injective (Poly K n) hd)
  dsimp only
  simp only [map_sum,map_smul,twist_base,twist_target] at h
  rw [← h, Finset.smul_sum]
  apply sum_congr rfl
  intro s _
  rw [Submodule.coe_smul_of_tower,smul_smul,signWeight]
  congr 1
  field_simp [G_ne K n]

variable {L : ι → Parent K n} {n3 : 3 ≤ n} {D : Finset ι}

theorem same_iff (full : Full L n3 D) :
    Same L n3 D ↔ ∀ i ∈ D, ∀ k ∈ D, ∀ Q ∈ J_phys K n (by omega),
      phi (L i) 2 (by omega) Q = 0 ↔ phi (L k) 2 (by omega) Q = 0 := by
  have h (i) (hi : i ∈ D) (Q : Op K n 2) :
      act Q.val (term (L i)).val = 0 ↔ phi (L i) 2 (by omega) Q = 0 := by
    rw [← mem_Ann _ (by omega : 2 ≤ n),← read_ker,LinearMap.mem_ker,PermExit1.read,
      LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
      inRad,Submodule.mem_comap,no_rad (full i hi).1,Submodule.mem_bot]
    rfl
  exact ⟨fun s i hi k hk Q hQ => (h i hi Q).symm.trans
    ((s i hi k hk Q hQ).trans (h k hk Q)), fun s i hi k hk Q hQ =>
      (h i hi Q).trans ((s i hi k hk Q hQ).trans (h k hk Q).symm)⟩

private theorem local_alignment (full : Full L n3 D) (same : Same L n3 D)
    (sp : Span L n3 D) : Nonempty (Alignment L n3 D) := by
  classical
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨i,hi,_⟩ := span_entry L n3 D sp (z,z)
  let R := fun k => if k ∈ D then L k else L i
  have eq (k : ι) (hk : k ∈ D) : R k = L k := ite_eq_left hk
  have nz (k t) : R k t ≠ 0 := by
    by_cases hk : k ∈ D
    · rw [eq k hk]; exact (full k hk).1.ne_zero _
    · rw [show R k = L i from ite_eq_right hk]; exact (full i hi).1.ne_zero _
  have rf : Full R n3 D := fun k hk => by rw [eq k hk]; exact full k hk
  have rs : Same R n3 D := fun k hk j hj Q hQ => by
    rw [eq k hk,eq j hj]; exact same k hk j hj Q hQ
  have rp : Span R n3 D := by
    unfold Span Z at sp ⊢
    rw [← sp]
    apply iSup_congr
    intro k
    exact iSup_congr fun hk => by rw [eq k hk]
  obtain ⟨A⟩ := alignment_exists R n3 nz D rf rs rp
  exact ⟨⟨A.ref,A.o,A.a,A.u,A.π,A.r,
    fun b j => by rw [←eq _ A.ref.property]; exact A.basis b j,
    by rw [←eq _ A.ref.property]; exact A.inv,
    fun j b t => by rw [←eq _ j.property]; exact A.axis j b t,
    fun j b c bc Q hQ => by
      rw [←eq _ j.property,←eq _ A.ref.property]; exact A.readings j b c bc Q hQ⟩⟩

theorem common_row (full : Full L n3 D) (same : Same L n3 D) (sp : Span L n3 D) :
    ∃ A : Alignment L n3 D, Monomial A.u ∧
      (∀ (i k : D) (q : Op K n 2), q ∈ J_phys K n (by omega) →
        phi (A.slot i) 2 (by omega) q = phi (A.slot k) 2 (by omega) q) ∧
      ∀ a, a ≠ A.a → ∀ k : D, ∃ t : D → K, (∃ i, t i ≠ 0) ∧
        ∀ i b, A.proj i a b = A.proj k a b + t i • A.u b := by
  obtain ⟨A⟩ := local_alignment full same sp
  obtain ⟨a,ha,_⟩ := spare n3 A.a A.a
  obtain ⟨_,_,_,_,hm⟩ := A.vary sp a ha
  refine ⟨A,hm,?_,?_⟩
  · intro i k q hq
    funext S
    obtain ⟨b,c,bc,he⟩ := Finset.card_eq_two.mp S.property
    change slotMap (A.slot i) q.val S.val = slotMap (A.slot k) q.val S.val
    rw [he,← pairVal_eq _ q bc,← pairVal_eq _ q bc]
    exact A.equal i k bc hq
  · intro r hr k
    obtain ⟨t,j,hj,he,_⟩ := A.vary sp r hr
    have zero : t A.ref = 0 := by
      have e := he A.ref a
      exact (smul_eq_zero.mp (add_left_cancel
        ((add_zero _).trans e)).symm).resolve_right (A.u.ne_zero _)
    refine ⟨fun i => t i - t k,?_,?_⟩
    · by_cases h : t k = 0
      · exact ⟨j,by simpa [h] using hj⟩
      · exact ⟨A.ref,by simpa [zero] using h⟩
    · intro i b
      rw [he i b,he k b,sub_smul]
      abel

theorem line_local (full : Full L n3 D) (same : Same L n3 D)
    (sp : Span L n3 D) : Line L D := by
  obtain ⟨A⟩ := local_alignment full same sp
  exact A.lines sp

end Paper1
