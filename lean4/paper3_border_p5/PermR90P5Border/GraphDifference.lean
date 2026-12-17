module

public import PermR90P5Border.PlaneGraph
public import PermR90P5Border.TwoPlane
public import PermR90P5Border.GraphSymmetry

/-! Primitive graph differences over an arbitrary valuation ring.
An integral bilinear contraction proves the mixed-block symmetry before
specialization, without reducing the summands of a polar expression. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Finset Expansion IsLocalRing LinearMap Quad

variable {F : Type*} [Field F] {T : Table F 5 15} {O : ValuationSubring F}
    {i j : Fin 15} {U : Sieve.Grid}

structure GraphDelta (G : PlaneGraph T O i U) (H : PlaneGraph T O j U) where
  d : O
  nonzero : d ≠ 0
  small : residue O d = 0
  D : Sieve.Shift O
  factor : ∀ u z, G.X u z - H.X u z = d * D u z
  live : ∃ u z, D u z = 1

theorem graph_difference (G : PlaneGraph T O i U) (H : PlaneGraph T O j U) (hne : G.X ≠ H.X) :
    Nonempty (GraphDelta G H) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ha
  let f (p : Cell 5 × Cell 5) : O := G.X p.1 p.2 - H.X p.1 p.2
  obtain ⟨p,_,hp⟩ := exists_max_image univ (fun q => O.valuation (f q : F))
    ⟨(a,b),mem_univ _⟩
  choose w hw using fun q => (O.valuation_le_iff _ _).mp (hp q (mem_univ _))
  have hg (q) : f q = f p * w q := by
    apply O.subtype_injective
    rw [map_mul, mul_comm]
    exact (hw q).symm
  have hn : f p ≠ 0 := by
    intro h
    have ht := hg (a,b)
    rw [h,zero_mul] at ht
    exact hb (sub_eq_zero.mp ht)
  refine ⟨⟨f p,hn,?_,fun u z => w (u,z),fun u z => hg (u,z),p.1,p.2,?_⟩⟩
  · simp only [f,map_sub,G.vanish,H.vanish,sub_self]
  · exact mul_left_cancel₀ hn ((hg p).symm.trans (mul_one _).symm)

namespace GraphDelta

set_option maxRecDepth 3000

variable {G : PlaneGraph T O i U} {H : PlaneGraph T O j U} (D : GraphDelta G H)

def red : Sieve.Shift (ResidueField O) := fun u z => residue O (D.D u z)

theorem red_ne : D.red ≠ 0 := by
  intro h
  obtain ⟨u,z,hh⟩ := D.live
  have he : residue O (D.D u z) = 0 := congrFun (congrFun h u) z
  rw [hh,map_one] at he
  exact one_ne_zero he

theorem restricted : Sieve.Restricted U D.red := by
  intro u z h
  have hne : G.X u z - H.X u z ≠ 0 := by
    rw [D.factor]
    exact mul_ne_zero D.nonzero (fun he => h (by rw [red,he,map_zero]))
  exact ⟨by by_contra hu; simp [G.outside u z hu,H.outside u z hu] at hne,
    fun hz => hne (by rw [G.inside u z hz,H.inside u z hz,sub_zero])⟩

/-- The coordinate annihilator of the second graph. -/
def ann (H : PlaneGraph T O j U) (z u : Cell 5) : O :=
  (if u = z then 1 else 0) - H.X u z

theorem ann_reduce (H : PlaneGraph T O j U) (z u : Cell 5) :
    residue O (ann H z u) = if u = z then 1 else 0 := by
  simp [ann,H.vanish,apply_ite (residue O)]

theorem ann_vanish (H : PlaneGraph T O j U) {z : Cell 5} (hz : z ∉ U)
    (v : Cell 5 → F) (hv : v ∈ planes T {j}) :
    ∑ u, O.subtype (ann H z u) * v u = 0 := by
  have ha : ∑ u, O.subtype (H.X u z) * v u = v z := by
    rw [H.graph v hv z hz]
    calc
      _ = ∑ u ∈ U, O.subtype (H.X u z) * v u := by
        symm
        apply sum_subset (subset_univ _)
        intro u _ hu
        rw [H.outside u z hu,map_zero,zero_mul]
      _ = _ := sum_congr rfl (fun u _ => mul_comm _ _)
  simp only [ann,map_sub,apply_ite O.subtype,map_one,map_zero,sub_mul,ite_mul,one_mul,
    zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,↓reduceIte,ha,sub_self]

theorem ann_difference {z : Cell 5} (hz : z ∉ U)
    (v : Cell 5 → F) (hv : v ∈ planes T {i}) :
    ∑ u, O.subtype (ann H z u) * v u =
    O.subtype D.d * ∑ u, O.subtype (D.D u z) * v u := by
  have hh (u) : ann H z u = ann G z u + D.d * D.D u z := by
    rw [← D.factor,ann,ann]
    abel
  simp only [hh,map_add,map_mul,add_mul,sum_add_distrib,ann_vanish G hz v hv,
    zero_add,mul_sum,mul_assoc]

/-- On parent i the first functional is d times the second direction.
On parent j it vanishes. This identity concerns the whole generic span. -/
theorem skew_generic {z w : Cell 5} (hz : z ∉ U) (hw : w ∉ U)
    {f : Grid 5 → F} (hf : f ∈ genericBatch T 2 {i,j}) :
    contract (fun u => O.subtype (ann H z u)) (fun u => O.subtype (D.D u w)) f =
    contract (fun u => O.subtype (ann H w u)) (fun u => O.subtype (D.D u z)) f := by
  suffices genericBatch T 2 {i,j} ≤ ker
      (contract (fun u => O.subtype (ann H z u)) (fun u => O.subtype (D.D u w)) -
       contract (fun u => O.subtype (ann H w u)) (fun u => O.subtype (D.D u z))) from
    sub_eq_zero.mp (mem_ker.mp (this hf))
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨l,hl⟩,s⟩, rfl⟩
  apply mem_ker.mpr
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp s.property
  dsimp only
  rw [LinearMap.sub_apply,sub_eq_zero,he,contract_product _ hab,contract_product _ hab]
  simp only [mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl
  · have ha : T.L l a ∈ planes T {l} := mem_planes (mem_singleton_self _) _
    have hb : T.L l b ∈ planes T {l} := mem_planes (mem_singleton_self _) _
    rw [D.ann_difference hz _ hb,D.ann_difference hz _ ha,
      D.ann_difference hw _ hb,D.ann_difference hw _ ha]
    ring
  · have ha : T.L l a ∈ planes T {l} := mem_planes (mem_singleton_self _) _
    have hb : T.L l b ∈ planes T {l} := mem_planes (mem_singleton_self _) _
    rw [ann_vanish H hz _ hb,ann_vanish H hz _ ha,ann_vanish H hw _ hb,ann_vanish H hw _ ha]
    simp

theorem skew_special {z w : Cell 5} (hz : z ∉ U) (hw : w ∉ U)
    {f : Grid 5 → ResidueField O} (hf : f ∈ batch T O 2 {i,j}) :
    contract (fun u => if u = z then 1 else 0) (fun u => D.red u w) f =
    contract (fun u => if u = w then 1 else 0) (fun u => D.red u z) f := by
  obtain ⟨v,hv,rfl⟩ := hf
  have he : contract (ann H z) (fun u => D.D u w) v =
      contract (ann H w) (fun u => D.D u z) v := by
    apply O.subtype_injective
    rw [map_contract,map_contract]
    exact D.skew_generic hz hw hv
  have hs := congrArg (residue O) he
  simp only [map_contract,ann_reduce] at hs
  exact hs

theorem rectangle {k : Type*} [Field k] (p : Boards 5 2) (X : Sieve.Shift k) (z w : Cell 5) :
    contract (fun u => if u = z then 1 else 0) (fun u => X u w) (frontVec k p) =
      6 * Sieve.prod p X z w := by
  rw [contract_apply,Sieve.prod,mul_sum,sum_eq_single_of_mem z (mem_univ _)]
  · apply sum_congr rfl
    intro b _
    rw [board_coeff,ite_eq_left rfl,one_mul]
    by_cases h : Sieve.Opp p z b
    · rw [ite_eq_left h]
      unfold Sieve.Opp at h
      rw [ite_eq_left h,mul_comm]
    · rw [ite_eq_right h]
      unfold Sieve.Opp at h
      rw [ite_eq_right h,mul_zero,mul_zero]
  · intro a _ ha
    simp [ha]

theorem symmetric [CharZero (ResidueField O)]
    (hp : ∀ p ∈ Heads.family (batch T O 2 {i,j}) 2,
      frontVec (ResidueField O) p ∈ batch T O 2 {i,j}) :
    Sieve.Symm (Heads.family (batch T O 2 {i,j}) 2) U D.red := by
  intro p ha z hz w hw
  apply mul_left_cancel₀ (show (6 : ResidueField O) ≠ 0 by norm_num)
  rw [← rectangle,← rectangle]
  exact D.skew_special hz hw (hp p ha)

theorem axis [CharZero (ResidueField O)] {S : Sieve.Grid}
    (hu : U.card = 5) (hS : S.card = 10) (hU : CoordinatePlane T O {i} U)
    (hV : CoordinatePlane T O {j} U) (hT : CoordinatePlane T O {i,j} S)
    (hA : 8 ≤ hits T O 2 {i,j})
    (hp : ∀ p ∈ Heads.family (batch T O 2 {i,j}) 2,
      frontVec (ResidueField O) p ∈ batch T O 2 {i,j}) :
    Sieve.Axis U ∧ Sieve.Uniform U S D.red :=
  Sieve.uniform hS hu (hU.mono hT (by simp)) (hA.trans (Heads.card_family _ _).ge)
    (two_plane_family hT hU hV) (D.symmetric hp) D.restricted D.red_ne

end GraphDelta
end PermR90P5Border.Bridge
