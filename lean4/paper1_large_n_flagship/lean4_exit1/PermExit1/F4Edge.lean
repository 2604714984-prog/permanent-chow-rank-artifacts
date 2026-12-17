module

public import PermExit1.F4Subset
public import PermExit1.F4Read

set_option maxHeartbeats 520000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def others (B : Finset ι) (b : ι) : Finset ι := by
  classical
  exact B.erase b

def blockRead (L : ι → Parent K n) (h : 1 ≤ n) (B : Finset ι) (b i : ι) :=
  (read (L i) 1 h).domRestrict (IF L (others B b) 1 h)

def Edge (L : ι → Parent K n) (h : 1 ≤ n) (B : Finset ι) (b i : ι) :=
  ∃ x, blockRead L h B b i x ≠ 0

def InvertibleEdges (L : ι → Parent K n) (h : 1 ≤ n) (B D : Finset ι) :=
  ∀ b ∈ B, ∀ i ∈ D, Edge L h B b i → Function.Bijective (blockRead L h B b i)

def SameOnEdges (L : ι → Parent K n) (h : 2 ≤ n) (B D : Finset ι) :=
  ∀ b ∈ B, ∀ i ∈ D, Edge L (by omega) B b i → ∀ Q ∈ J_phys K n h,
    act Q.val (term (L b)).val = 0 ↔ act Q.val (term (L i)).val = 0

variable [CharZero K] {L : ι → Parent K n} {n3 : 3 ≤ n} {D B : Finset ι}

theorem mem_if_read (L : ι → Parent K n) (h : 1 ≤ n) (B : Finset ι) (x : Op K n 1) :
    x ∈ IF L B 1 h ↔ ∀ i ∈ B, read (L i) 1 h x = 0 := by
  simp only [IF,Submodule.mem_iInf,← read_ker,mem_ker]

theorem block_iso (bb : BasisBlocks L n3 B) (b : ι) (hb : b ∈ B) :
    Function.Bijective (blockRead L (by omega) B b b) := by
  classical
  have h1 : 1 ≤ n := by omega
  constructor
  · intro x y he
    apply Subtype.ext
    apply bb.1
    change (fun i : B => read (L i) 1 h1 x.val) = fun i : B => read (L i) 1 h1 y.val
    funext i
    by_cases hi : i.val = b
    · rw [hi]; exact he
    · have hm : i.val ∈ others B b := mem_erase.mpr ⟨hi,i.property⟩
      exact ((mem_if_read _ _ _ _).mp x.property i hm).trans
        ((mem_if_read _ _ _ _).mp y.property i hm).symm
  · intro u
    let t : B := ⟨b,hb⟩
    let v : ∀ i : B, Qi (L i) 1 h1 := Pi.single t u
    obtain ⟨x,hx⟩ := bb.2 v
    have he (i : B) : read (L i) 1 h1 x = v i := congrFun
      (show (fun i : B => read (L i) 1 h1 x) = v from hx) i
    have hm : x ∈ IF L (others B b) 1 h1 := by
      apply (mem_if_read L h1 _ x).mpr
      intro i hi
      obtain ⟨ne,hi⟩ := mem_erase.mp hi
      exact (he ⟨i,hi⟩).trans (Pi.single_eq_of_ne (show (⟨i,hi⟩ : B) ≠ t from
        fun e => ne (congrArg Subtype.val e)) _)
    exact ⟨⟨x,hm⟩,(he t).trans (Pi.single_eq_same _ _)⟩

theorem invertible_edges [Fintype ι] (f3 : DoubleShadow n) (full : Full L n3 D)
    (first : First L n3 D 1 (by omega)) (sub : B ⊆ D) (bb : BasisBlocks L n3 B) :
    InvertibleEdges L (by omega) B D := by
  classical
  intro b hb i hi edge
  have h1 : 1 ≤ n := by omega
  have hn : 2 ≤ n := by omega
  let E := others B b
  obtain ⟨x,hx⟩ := edge
  have ne : i ∉ E := fun he => hx ((mem_if_read L h1 E x.val).mp x.property i he)
  have hs : E ⊆ D := (erase_subset _ _).trans sub
  let f := blockRead L h1 B b i
  have hr : finrank K (range f) = n := by
    have hv : vInc L hn E i 1 h1 = finrank K (range f) := by
      unfold vInc Vij
      rw [ordinary_ker]
      rfl
    have dich := (subset_step f3 full first E hs i hi ne).1
    rw [hv,Submodule.finrank_eq_zero] at dich
    exact dich.resolve_left fun h => hx (show f x ∈ (⊥ : Submodule K _) by
      rw [← h];exact mem_range_self _ _)
  have hd : finrank K (Qi (L i) 1 h1) = n := (full_rank (full i hi).1 1 h1).trans
    (Nat.choose_one_right n)
  have he : finrank K ↥(IF L E 1 h1) = finrank K (Qi (L i) 1 h1) := by
    rw [hd, (LinearEquiv.ofBijective _ (block_iso bb b hb)).finrank_eq]
    exact (full_rank (full b (sub hb)).1 1 h1).trans (Nat.choose_one_right n)
  have sur : Function.Surjective f := range_eq_top.mp (Submodule.eq_top_of_finrank_eq (hr.trans hd.symm))
  exact ⟨(injective_iff_surjective_of_finrank_eq_finrank (K := K) (V := ↥(IF L E 1 h1)) (V₂ := Qi (L i) 1 h1) (f := f) he).mpr sur,sur⟩

theorem detect_cubic (P : Parent K n) (hn : 3 ≤ n)
    (q : Op K n 2) (kill : ∀ x : Op K n 1, act (mulOp x q).val (term P).val = 0) :
    act q.val (term P).val = 0 := by
  have hx (g : Cell n) : pderiv g (act q.val (term P).val) = 0 := by
    rw [← act_X,← act_mul]
    exact kill (cellOp K g)
  have e := euler (diff (show 2 ≤ n by omega) q (term P))
  simp only [diff_val,hx,mul_zero,sum_const_zero] at e
  exact (smul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

theorem edge_same (full : Full L n3 D) (sub : B ⊆ D)
    (inv : InvertibleEdges L (by omega) B D)
    (eq : IP K n 3 n3 ⊓ IF L B 3 n3 = IP K n 3 n3 ⊓ IF L D 3 n3) :
    SameOnEdges L (by omega) B D := by
  classical
  intro b hb i hi ed
  have hn : 2 ≤ n := by omega
  have h1 : 1 ≤ n := by omega
  let W := fun k => IP K n 2 hn ⊓ Ann (term (L k)) 2 hn
  have hd (k) (hk : k ∈ D) : n.choose 2 + finrank K ↥(W k) = finrank K (IP K n 2 hn) := by
    have e := restrict_rank_add (read (L k) 2 hn) (IP K n 2 hn)
    rw [rk,range_domRestrict,full_read hn (full k hk),finrank_top,read_ker] at e
    rw [← full_rank (full k hk).1 2 hn]
    exact e
  have le : W b ≤ W i := by
    intro q hq
    refine ⟨hq.1,(mem_Ann _ hn _).mpr (detect_cubic _ n3 q ?_)⟩
    intro x
    obtain ⟨y,hy⟩ := (inv b hb i hi ed).2 (read (L i) 1 h1 x)
    have h : mulOp y.val q ∈ IP K n 3 n3 ⊓ IF L B 3 n3 := by
      refine ⟨(mem_Ann _ n3 _).mpr ?_,(mem_IF _ _ _ _ _).mpr ?_⟩
      · rw [mulOp_val,act_mul,(mem_Ann _ hn q).mp hq.1,map_zero]
      · intro k hk
        by_cases he : k = b
        · rw [he,mulOp_val,act_mul,(mem_Ann _ hn q).mp hq.2,map_zero]
        · rw [mulOp_val,mul_comm,act_mul,(mem_IF _ _ _ _ _).mp y.property k
            (show k ∈ others B b from mem_erase.mpr ⟨he,hk⟩),map_zero]
    rw [eq] at h
    have hu := (mem_IF _ _ _ _ _).mp h.2 i hi
    have hv : x - y.val ∈ Ann (term (L i)) 1 h1 := by
      rw [← read_ker,mem_ker,map_sub,sub_eq_zero]
      exact hy.symm
    have hh := (mem_Ann _ _ _).mp hv
    rw [Submodule.coe_sub,map_sub,LinearMap.sub_apply,sub_eq_zero] at hh
    rw [mulOp_val,mul_comm,act_mul,hh,← act_mul,mul_comm]
    exact hu
  have he := Submodule.eq_of_le_of_finrank_le le
    (Nat.add_left_cancel ((hd i hi).trans (hd b (sub hb)).symm)).le
  intro q hq
  rw [← mem_Ann _ hn,← mem_Ann _ hn]
  exact ⟨fun h => (show q ∈ W i by rw [← he];exact ⟨hq,h⟩).2,
    fun h => (show q ∈ W b by rw [he];exact ⟨hq,h⟩).2⟩

end PermExit1.F4_0
