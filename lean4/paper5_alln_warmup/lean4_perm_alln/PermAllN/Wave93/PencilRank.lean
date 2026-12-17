module
public import PermAllN.Wave93.Readout

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

open Filter
variable {V Z P : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup Z] [Module K Z] [AddCommGroup P] [Module K P]

theorem rank_open (f g : V →ₗ[K] Z) :
    ∀ᶠ t : K in cofinite, rk f ≤ rk (f + t • g) := by
  classical
  let H := LinearMap.range f
  let e := (Module.finBasis K H).equivFun
  obtain ⟨u,hu⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let a := u.comp e.symm.toLinearMap
  have ha (x) : f (a x) = (e.symm x).val := congrArg Subtype.val
    (LinearMap.congr_fun hu (e.symm x))
  have hi : Function.Injective (f.comp a) := by
    intro x y h
    exact e.symm.injective (Subtype.ext ((ha x).symm.trans (h.trans (ha y))))
  obtain ⟨b,hb⟩ := (f.comp a).exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  let A := fun t : K => LinearMap.toMatrix' (b.comp ((f + t • g).comp a))
  have hA : Reg (fun t => (A t).det) := by
    apply Reg.det
    intro i j
    let z := a (Pi.single j 1)
    change Reg (fun t : K => b ((f + t • g) z) i)
    have h (t : K) : b ((f + t • g) z) i = b (f z) i + t * b (g z) i := by
      change b (f z + t • g z) i = _
      rw [map_add,map_smul]; rfl
    simp_rw [h]
    exact (Reg.const (b (f z) i)).add (Reg.param.mul (Reg.const (b (g z) i)))
  have hn : (A 0).det ≠ 0 := by simp [A,hb]
  apply (hA.eventually hn).mono
  intro t ht
  have hi' : Function.Injective ((f + t • g).comp a) := by
    intro x y he
    apply Matrix.mulVec_injective_of_det_ne_zero ht
    simp only [A,toMatrix'_mulVec,comp_apply] at *
    exact congrArg b he
  have hh := Submodule.finrank_mono (range_comp_le_range a (f + t • g))
  rw [finrank_range_of_inj hi',finrank_pi,Fintype.card_fin] at hh
  exact hh

variable [Infinite K]

/-- Every kernel vector at a maximal-rank point belongs to the span of
kernels at nonzero parameters. The conclusion works in a fixed quotient. -/
theorem specialize_kernel (f g : V →ₗ[K] Z)
    (hm : ∀ t : K, rk (f + t • g) ≤ rk f)
    (S : Submodule K V) (hs : ∀ t : K, t ≠ 0 → ker (f + t • g) ≤ S) :
    ker f ≤ S := by
  obtain ⟨t,ht,ho⟩ := ((eventually_cofinite_ne (0 : K)).and
    (rank_open (f.domRestrict S) (g.domRestrict S))).exists
  have ht' := restrict_rank (f + t • g) S
  rw [inf_eq_right.mpr (hs t ht)] at ht'
  have hf := restrict_rank f S
  have ha := (f + t • g).finrank_range_add_finrank_ker
  have hb := f.finrank_range_add_finrank_ker
  have hc := hm t
  change rk (f.domRestrict S) ≤ rk ((f + t • g).domRestrict S) at ho
  suffices h : S ⊓ ker f = ker f from inf_eq_right.mp h
  apply Submodule.eq_of_le_of_finrank_le inf_le_right
  unfold rk at *
  omega

omit [Infinite K] in
theorem rank_max (T : P →ₗ[K] V →ₗ[K] Z) :
    ∃ q, ∀ r, rk (T r) ≤ rk (T q) := by
  classical
  let s := (Finset.range (finrank K V + 1)).filter (fun a => ∃ p, rk (T p) = a)
  have h (p) : rk (T p) ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (finrank_range_le _)),p,rfl⟩
  obtain ⟨m,hm,he⟩ := exists_max_image s id ⟨_,h 0⟩
  obtain ⟨p,rfl⟩ := (mem_filter.mp hm).2
  exact ⟨p,fun r => he _ (h r)⟩

theorem simultaneous {ι : Type*} {E F : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)]
    [∀ i, AddCommGroup (F i)] [∀ i, Module K (F i)]
    (T : ∀ i, P →ₗ[K] E i →ₗ[K] F i) (s : Finset ι) :
    ∃ q, ∀ i ∈ s, ∀ r, rk (T i r) ≤ rk (T i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨p,hp⟩ := rank_max (T i)
    let x := fun t : K => q + t • (p-q)
    have a : ∀ᶠ t in cofinite, ∀ j ∈ s, rk (T j q) ≤ rk (T j (x t)) := by
      apply (eventually_all_finset _).mpr
      intro j _
      simpa only [x,map_add,map_smul] using rank_open (T j q) (T j (p-q))
    have b : ∀ᶠ t : K in cofinite, rk (T i p) ≤ rk (T i (x t)) := by
      have h : Tendsto (fun t : K => t-1) cofinite cofinite :=
        (show Function.Injective (fun t : K => t-1) from fun _ _ e =>
          sub_left_inj.mp e).tendsto_cofinite
      apply (h.eventually (rank_open (T i p) (T i (p-q)))).mono
      intro t ht
      have hx : x t = p + (t-1) • (p-q) := by
        simp only [x,sub_smul,one_smul]; abel
      rw [hx,map_add,map_smul]
      exact ht
    obtain ⟨t,ha,hb⟩ := (a.and b).exists
    refine ⟨x t,fun j hj r => ?_⟩
    rcases mem_insert.mp hj with rfl|h
    · exact (hp r).trans hb
    exact (hq j h r).trans (ha j h)

end PermAllN.Wave93
