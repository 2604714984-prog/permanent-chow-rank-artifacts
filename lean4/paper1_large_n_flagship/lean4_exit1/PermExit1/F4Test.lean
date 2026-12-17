module

public import PermExit1.F4Read

set_option maxHeartbeats 460000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial Board
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

open scoped Classical

def rect (a b j k : Fin n) (ab : a ≠ b) (jk : j ≠ k) : Board.Data n :=
  ⟨({a,b},{j,k}),by simp [ab,jk]⟩

theorem test_cells (s : Board.Data n) (a b j k : Fin n) :
    Board.test s (act (X (a,j)*X (b,k)) (target K n).val) =
      if Match (graph (opposite s) + (Finsupp.single (a,j) 1 + Finsupp.single (b,k) 1))
      then (1 : K) else 0 := by
  rw [X,X,monomial_mul_monomial,one_mul,test_apply]

theorem test_rect (a b j k : Fin n) (ab : a ≠ b) (jk : j ≠ k) (u v : Fin n) :
    Board.test (rect a b j k ab jk) (act (X (u,v)*X (b,k)) (target K n).val) =
      if (u,v) = (a,j) then (1 : K) else 0 := by
  classical
  rw [test_cells]
  have iff : Match (graph (opposite (rect a b j k ab jk)) +
      (Finsupp.single (u,v) 1 + Finsupp.single (b,k) 1)) ↔ (u,v) = (a,j) := by
    rw [match_iff]
    simp only [rows_add,cols_add,rows_graph,cols_graph,opposite,rect,mem_compl,
      mem_insert,mem_singleton,rows_single,cols_single,Prod.mk.injEq]
    constructor
    · rintro ⟨h₁,h₂⟩
      have ha := h₁ a
      have hj := h₂ j
      simp [ab.symm,jk.symm] at ha hj
      exact ⟨ha,hj⟩
    · rintro ⟨rfl,rfl⟩
      constructor <;> intro t <;> split_ifs <;> grind
  simp only [iff]

theorem test_out (a b j k : Fin n) (ab : a ≠ b) (jk : j ≠ k) (u v r t : Fin n)
    (out : (u ≠ a ∧ u ≠ b) ∨ (v ≠ j ∧ v ≠ k)) :
    Board.test (rect a b j k ab jk) (act (X (r,t)*X (u,v)) (target K n).val) = (0 : K) := by
  rw [test_cells,ite_eq_right]
  rw [match_iff]
  rintro ⟨h₁,h₂⟩
  rcases out with ⟨h,h'⟩|⟨h,h'⟩
  · have := h₁ u; simp [rows_add,rows_graph,opposite,rect,h,h'] at this
  · have := h₂ v; simp [cols_add,cols_graph,opposite,rect,h,h'] at this

def coords1 (q : Op K n 1) := (linear K n).symm (show Hom K n 1 from q)

theorem expand1 (q : Op K n 1) : q.val = ∑ g, coords1 q g • X g :=
  congrArg Subtype.val ((linear K n).apply_symm_apply (show Hom K n 1 from q)) |>.symm

theorem test_one (a b j k : Fin n) (ab : a ≠ b) (jk : j ≠ k) (q : Op K n 1) :
    Board.test (rect a b j k ab jk) (act (q.val*X (b,k)) (target K n).val) =
      coords1 q (a,j) := by
  rw [expand1]
  simp only [sum_mul,smul_mul_assoc,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul]
  rw [sum_eq_single (a,j)]
  · rw [test_rect,ite_eq_left rfl,mul_one]
  · rintro ⟨u,v⟩ _ h;rw [test_rect,ite_eq_right h,mul_zero]
  · simp

theorem cell_center (n3 : 3 ≤ n) (A : Cell n → Op K n 1)
    (h : ∀ g l, act ((A g).val * X l) (target K n).val =
      act ((A l).val * X g) (target K n).val) :
    ∃ c : K, ∀ g, (A g).val = c • X g := by
  have off (g f : Cell n) (ne : f ≠ g) : coords1 (A g) f = 0 := by
    obtain ⟨a,j⟩ := f
    obtain ⟨u,v⟩ := g
    obtain ⟨b,ba,bu⟩ := F4_T.T.spare n3 a u
    obtain ⟨k,kj,kv⟩ := F4_T.T.spare n3 j v
    have out : (u ≠ a ∧ u ≠ b) ∨ (v ≠ j ∧ v ≠ k) := by grind
    rw [← test_one a b j k ba.symm kj.symm,h,expand1]
    simp only [sum_mul,smul_mul_assoc,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      smul_eq_mul]
    apply sum_eq_zero
    rintro ⟨r,t⟩ _
    rw [test_out _ _ _ _ _ _ _ _ _ _ out,mul_zero]
  have diag (g) : (A g).val = coords1 (A g) g • X g := by
    rw [expand1]
    exact sum_eq_single_of_mem _ (mem_univ g) fun f _ ne => by rw [off _ _ ne,zero_smul]
  have eq (a b j k) (ab : a ≠ b) (jk : j ≠ k) :
      coords1 (A (a,j)) (a,j) = coords1 (A (b,k)) (b,k) := by
    rw [← test_one a b j k ab jk,h,diag,smul_mul_assoc,mul_comm (X _),map_smul,
      LinearMap.smul_apply,map_smul,test_rect,ite_eq_left rfl,smul_eq_mul,mul_one]
  let z : Fin n := ⟨0,by omega⟩
  refine ⟨coords1 (A (z,z)) (z,z),?_⟩
  rintro ⟨a,j⟩
  obtain ⟨b,ba,bz⟩ := F4_T.T.spare n3 a z
  obtain ⟨k,kj,kz⟩ := F4_T.T.spare n3 j z
  rw [diag,eq a b j k ba.symm kj.symm,eq b z k z bz kz]

end PermExit1.F4_0
