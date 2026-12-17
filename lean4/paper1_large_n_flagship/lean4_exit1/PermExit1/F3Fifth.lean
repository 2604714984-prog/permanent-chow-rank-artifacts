module

public import PermExit1.F3Missing

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Finset MvPolynomial

variable {K : Type*} [Field K] {n : ℕ} {L : Parent K n} {k : Fin n}

def skips (L : Parent K n) (k : Fin n) (q : Poly K n) := ∀ T, k ∈ T → slotMap L q T = 0

theorem skipsCell {a : Cell n} (e : L k a = 0) : skips L k (X a) := by
  intro T ht
  by_cases h : T.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    obtain rfl := mem_singleton.mp ht
    exact (slotMap_X L a k).trans e
  · exact slotMap_support L (cellOp K a) T h

variable {u v : Poly K n}

theorem skips.mul (hu : skips L k u) (hv : skips L k v) : skips L k (u*v) := by
  intro T ht
  rw [slotMap_mul,sqMul_apply]
  apply sum_eq_zero
  intro S _
  by_cases h : k ∈ S
  · rw [hu S h,zero_mul]
  · rw [hv _ (mem_sdiff.mpr ⟨ht,h⟩),mul_zero]

theorem skips.sub (hu : skips L k u) (hv : skips L k v) : skips L k (u-v) := by
  intro T ht
  rw [map_sub,Pi.sub_apply,hu T ht,hv T ht,sub_zero]

theorem skips.extend {a : Cell n} (hu : skips L k u) (nz : slotMap L u ≠ 0)
    (hitK : L k a ≠ 0) : ¬skips L k (u * X a) := by
  intro e
  apply nz
  funext T
  by_cases hk : k ∈ T
  · exact hu T hk
  have z := e (insert k T) (mem_insert_self ..)
  rw [extraCell,sum_eq_single_of_mem k (mem_insert_self ..),erase_insert hk] at z
  · exact (mul_eq_zero.mp z).resolve_left hitK
  intro j _ ne
  rw [hu _ (mem_erase.mpr ⟨ne.symm,mem_insert_self ..⟩),mul_zero]

theorem skips.neZero (h : ¬skips L k u) : slotMap L u ≠ 0 := by
  intro e
  exact h (fun T _ ↦ by rw [e];rfl)

theorem cellSupply {hn : 1 ≤ n} (full : width L hn = n) (k : Fin n) :
    ∃ a, L k a ≠ 0 := by
  by_contra! h
  obtain ⟨c,e⟩ := expandSlot full k
  have f := congrFun e {k}
  simp [slotMap_X,h,unit] at f

/-- A diagonal on two different singleton slots has nonzero product,
    and its square vanishes. -/
theorem cornerPair {a b : Cell n} {i j : Fin n} (ha : supportPair L a = {i})
    (hb : supportPair L b = {j}) (ij : i ≠ j) :
    ∃ t : K, t ≠ 0 ∧ slotMap L (X a * X b) = t • unit K {i,j} := by
  obtain ⟨hi,e⟩ := singleForm ha
  obtain ⟨hj,f⟩ := singleForm hb
  refine ⟨L i a * L j b,mul_ne_zero hi hj,?_⟩
  rw [slotMap_mul,e,f,map_smul sqMul,LinearMap.smul_apply,map_smul,smul_smul,sqMul_basis]
  simp [mulBasis,ij]

theorem twoDiags [CharZero K] {S T : Finset (Fin n)} {r t : K}
    (e : slotMap L u = r • unit K S) (f : slotMap L v = t • unit K T)
    (s : S.Nonempty) (t' : T.Nonempty) (d : Disjoint S T) (hr : r ≠ 0) (ht : t ≠ 0) :
    slotMap L ((u-v)^2) ≠ 0 := by
  have ne : ¬ Disjoint S S := by simp [s.ne_empty]
  have nf : ¬ Disjoint T T := by simp [t'.ne_empty]
  have eq : slotMap L ((u-v)^2) = (-(2:K)*r*t) • unit K (S ∪ T) := by
    rw [show (u-v)^2 = u*u + v*v - (u*v + u*v) from by ring]
    simp only [map_sub,map_add,slotMap_mul,e,f,map_smul,LinearMap.smul_apply,smul_smul,
      sqMul_basis,mulBasis,ite_eq_right ne,ite_eq_right nf,ite_eq_left d,smul_zero,add_zero,zero_sub,
      ← add_smul,← neg_smul]
    congr 1
    ring
  rw [eq]
  intro z
  have h := congrFun z (S ∪ T)
  simp [unit,hr,ht] at h

theorem fifthSlot [CharZero K] {n2 : 2 ≤ n} (hn : 4 < n)
    (proper : J_i L n2 ≠ ⊤) (full : width L (by omega) = n) (noW1 : noAxisCube L) :
    ∃ i j a c k, slotMap L ((minorTwo K false i j a c)^2) ≠ 0 ∧
      skips L k (minorTwo K false i j a c) := by
  obtain ⟨x,y,h⟩ := existsMissing full proper
  obtain ⟨u,hu⟩ := h.single noW1
  obtain ⟨v,hv⟩ := h.flip.single noW1
  obtain ⟨r,hr⟩ := h.swap.single noW1
  obtain ⟨s,hs⟩ := h.swap.flip.single noW1
  have uv := h.other hu hv (Or.inl rfl)
  have rs := h.swap.other hr hs (Or.inl rfl)
  have ur := h.other hu hr (Or.inr rfl)
  have us := h.other hu hs (Or.inl rfl)
  have vr := h.flip.other hv hr (Or.inl rfl)
  have vs := h.flip.other hv hs (Or.inr rfl)
  obtain ⟨t,nt,et⟩ := cornerPair hu hv uv
  obtain ⟨w,nw,ew⟩ := cornerPair hr hs rs
  have dj : Disjoint ({u,v} : Finset (Fin n)) {r,s} := by
    simp [ur.symm,us.symm,vr.symm,vs.symm]
  have lt : (({u,v} : Finset (Fin n)) ∪ {r,s}).card < (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt ((card_union_le ..).trans (by simp [uv,rs] : _ ≤ 4)) hn
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card lt
  have eq (q : Poly K n) {a : K} {S : Finset (Fin n)}
      (he : slotMap L q = a • unit K S) (ne : k ∉ S) : skips L k q := by
    intro T ht
    have d : T ≠ S := by rintro rfl;exact ne ht
    simp [he,unit,d]
  exact ⟨x.1,y.1,x.2,y.2,k,twoDiags et ew (insert_nonempty ..) (insert_nonempty ..) dj nt nw,
    (eq _ et (fun h' ↦ hk (mem_union_left _ h'))).sub (eq _ ew (fun h' ↦ hk (mem_union_right _ h')))⟩

theorem rectOrThird [CharZero K] (L : Parent K n) (n2 : 2 ≤ n) (hn : 4 < n)
    (full : width L (by omega) = n) (proper : J_i L n2 ≠ ⊤) (noW1 : noAxisCube L) :
    (∃ I J, slotMap L (det3 K false I J) ≠ 0) ∨
    (∃ o u v a c b, slotMap L ((minorTwo K o u v a c)^2 * X (orient o u b)) ≠ 0) := by
  obtain ⟨i,j,a,c,k,nz,sk⟩ := fifthSlot hn proper full noW1
  obtain ⟨⟨z,t⟩,hitK⟩ := cellSupply full k
  apply or_iff_not_imp_right.mpr
  intro hnz
  let M := minorTwo K false i j a c
  have axes (o : Bool) (u v r s b : Fin n) (eq : (minorTwo K o u v r s)^2 = M^2) :
      skips L k (X (orient o u b)) := by
    apply skipsCell
    by_contra hit'
    apply hnz
    refine ⟨o,u,v,r,s,b,?_⟩
    rw [eq]
    have hs : skips L k (M^2) := by rw [pow_two];exact sk.mul sk
    exact skips.neZero (hs.extend nz hit')
  have row₁ (w) : skips L k (X (i,w)) := axes false i j a c w rfl
  have row₂ (w) : skips L k (X (j,w)) := axes false j i a c w (by simp [M,minorTwo,orient];ring)
  have col₁ : skips L k (X (z,a)) := axes true a c i j z (by simp [M,minorTwo,orient];ring)
  have col₂ : skips L k (X (z,c)) := axes true c a i j z (by simp [M,minorTwo,orient];ring)
  have minor (r s) : skips L k (minorTwo K false i j r s) :=
    ((row₁ r).mul (row₂ s)).sub ((row₁ s).mul (row₂ r))
  have first := ((minor c t).mul col₁).sub ((minor a t).mul col₂)
  have nv : slotMap L M ≠ 0 := by
    intro e
    apply nz
    change slotMap L (M^2) = 0
    rw [pow_two,slotMap_mul,e,map_zero]
  refine ⟨![i,j,z],![a,c,t],?_⟩
  intro zero
  apply sk.extend nv hitK
  intro T ht
  change slotMap L ((minorTwo K false i j c t * X (z,a) -
    minorTwo K false i j a t * X (z,c)) + M * X (z,t)) = 0 at zero
  have E := congrFun zero T
  rwa [map_add,Pi.add_apply,first T ht,zero_add] at E

end PermExit1.F3
