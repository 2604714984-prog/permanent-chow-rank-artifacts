module
public import PermExit4.AffineHull

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4

variable {Z K : Type*} [CommRing Z] [Field K]

def products (L : AddSubgroup Z) : ℕ → Set Z
  | 0 => {1}
  | n+1 => {x | ∃ a ∈ L, ∃ b ∈ products L n, a*b = x}

variable {L : AddSubgroup Z} {u v w x : Z} {n : ℕ}

theorem prod_cons (hu : u ∈ L) (hv : v ∈ products L n) : u*v ∈ products L (n+1) :=
  ⟨_,hu,_,hv,rfl⟩

@[simp] theorem prod_one_iff : x ∈ products L 1 ↔ x ∈ L := by
  simp [products]

theorem prod_step (h : u ∈ products L (n+1)) :
    ∃ a ∈ L, ∃ b ∈ products L n, a*b = u := h

def delta (f : Z → K) (u : Z) (x : Z) := f (x+u)-f x

def crossDiff (f : Z → K) (u v x : Z) := delta (delta f u) v x

theorem cross_symm (f : Z → K) (u v x : Z) : crossDiff f u v x = crossDiff f v u x := by
  simp only [crossDiff,delta,add_right_comm x v u]
  ring

variable {C : AddSubmonoid Z} {f : Z → K}
theorem cross_add (hv : v ∈ C) (hx : x ∈ C)
    (h : ∀ y ∈ C, crossDiff f u w y = 0) :
    crossDiff f (u+w) v x = crossDiff f u v x + crossDiff f w v x := by
  have e := h _ (C.add_mem hx hv)
  have g := h _ hx
  simp only [crossDiff,delta,add_assoc,add_comm w u] at e g ⊢
  linear_combination e - g

theorem cross_quadratic [CharZero K] (f : Z → K) (x u v : Z)
    (h1 : crossDiff f u u x = 0) (h2 : crossDiff f v v x = 0)
    (h3 : crossDiff f (v-u) (v-u) (x+u+u) = 0) :
    crossDiff f u v x = 0 := by
  simp only [crossDiff,delta,show x+u+u+(v-u) = x+v+u by abel,
    show x+v+u+(v-u) = x+v+v by abel] at h1 h2 h3 ⊢
  linear_combination (h1+h2-h3)/2

/-- Swapping the first slots negates the mixed difference. -/
theorem swap_slots {a d b c : Z} (ha : a ∈ L) (hd : d ∈ L)
    (hb : b ∈ products L (n+1)) (hc : c ∈ products L (n+1))
    (hm : ∀ t ∈ products L (n+2), w*t ∈ C)
    (h : ∀ t ∈ L, ∀ p ∈ products L (n+1), ∀ q ∈ products L (n+1), ∀ y ∈ C,
      crossDiff f (w*t*p) (w*t*q) y = 0) (hx : x ∈ C) :
    crossDiff f (w*a*b) (w*d*c) x = -crossDiff f (w*d*b) (w*a*c) x := by
  have mem (t p) (ht : t ∈ L) (hp : p ∈ products L (n+1)) : w*t*p ∈ C := by
    rw [mul_assoc]
    exact hm _ (prod_cons ht hp)
  have same (p) (hp : p ∈ products L (n+1)) (y) (hy : y ∈ C) :
      crossDiff f (w*a*p) (w*d*p) y = 0 := by
    obtain ⟨t,ht,r,hr,rfl⟩ := prod_step hp
    rw [show w*a*(t*r) = w*t*(a*r) by ring, show w*d*(t*r) = w*t*(d*r) by ring]
    exact h t ht _ (prod_cons ha hr) _ (prod_cons hd hr) y hy
  have e := h _ (L.add_mem ha hd) b hb c hc x hx
  have hh := mem _ _ (L.add_mem ha hd) hc
  rw [mul_add,add_mul] at hh
  rw [mul_add,add_mul,add_mul,cross_add hh hx (same b hb),cross_symm,
    cross_add (mem _ _ ha hb) hx (same c hc),cross_symm _ (w*d*b),
    cross_add (mem _ _ hd hb) hx (same c hc),cross_symm _ (w*a*c) (w*a*b),
    cross_symm _ (w*d*c) (w*a*b),cross_symm _ (w*a*c) (w*d*b),cross_symm _ (w*d*c) (w*d*b),h a ha b hb c hc x hx,
    h d hd b hb c hc x hx] at e
  linear_combination e

/-- The transposition within one product is three transpositions across the pair. -/
theorem mixed_zero [CharZero K] (hn : 0 < n)
    (hm : ∀ t ∈ products L n, w*t ∈ C)
    (h : ∀ t ∈ products L n, ∀ y ∈ C, crossDiff f (w*t) (w*t) y = 0)
    (hu : u ∈ products L n) (hv : v ∈ products L n) (hx : x ∈ C) :
    crossDiff f (w*u) (w*v) x = 0 := by
  induction n generalizing w u v x with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      apply cross_quadratic _ _ _ _ (h _ hu _ hx) (h _ hv _ hx)
      rw [← mul_sub]
      exact h _ (prod_one_iff.mpr (L.sub_mem (prod_one_iff.mp hv) (prod_one_iff.mp hu))) _
        (C.add_mem (C.add_mem hx (hm _ hu)) (hm _ hu))
    | succ n =>
      have common (t) (ht : t ∈ L) (p) (hp : p ∈ products L (n+1))
          (q) (hq : q ∈ products L (n+1)) (y) (hy : y ∈ C) :
          crossDiff f (w*t*p) (w*t*q) y = 0 := by
        apply ih (by omega) _ _ hp hq hy
        · intro a ha; rw [mul_assoc]; exact hm _ (prod_cons ht ha)
        · intro a ha; rw [mul_assoc]; exact h _ (prod_cons ht ha)
      obtain ⟨a,ha,b,hb,rfl⟩ := prod_step hu
      obtain ⟨e,he,r,hr,rfl⟩ := prod_step hb
      obtain ⟨d,hd,c,hc,rfl⟩ := prod_step hv
      have h1 := swap_slots ha hd (prod_cons he hr) hc hm common hx
      have h2 := swap_slots he ha (prod_cons hd hr) hc hm common hx
      have h3 := swap_slots hd he (prod_cons ha hr) hc hm common hx
      rw [show w*e*(d*r) = w*d*(e*r) by ring, show w*a*(d*r) = w*d*(a*r) by ring] at h2
      rw [show w*e*(a*r) = w*a*(e*r) by ring] at h3
      rw [← mul_assoc w a, ← mul_assoc w d]
      linear_combination (h1 - h2 + h3)/2

end PermExit4

