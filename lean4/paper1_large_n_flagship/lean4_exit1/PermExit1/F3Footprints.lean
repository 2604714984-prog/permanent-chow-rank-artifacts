module

public import PermExit1.F3SourceRead

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset MvPolynomial

variable {K : Type*} [Field K] {n d : ℕ} {L : Parent K n}

def footprint (a : Fin d → Cell n) :=
  (univ.image fun i ↦ (a i).1, univ.image fun i ↦ (a i).2)

theorem sameFootprint {a b : Fin d → Cell n} (h : letters a = letters b) :
    footprint a = footprint b := by
  have le {x y : Fin d → Cell n} (e : letters x = letters y) : footprint x ≤ footprint y := by
    constructor <;> intro z hz <;> obtain ⟨i,_,rfl⟩ := mem_image.mp hz <;>
      obtain ⟨j,hj⟩ := lettersHit e i <;> exact mem_image.mpr ⟨j,mem_univ _,by rw [hj]⟩
  exact le_antisymm (le h) (le h.symm)

def occursAt (a : Fin d → Cell n) (q : Poly K n) : Prop :=
  (∀ v, (∀ i, precedes (v i) (a i)) → productRead v q ≠ 0) ∧
    ∀ b : Fin d → Cell n, ∀ v, (∀ i, precedes (v i) (b i)) →
      score b ≤ score a → footprint b ≠ footprint a → productRead v q = 0

def plainWord (K : Type*) [Field K] (a : Fin d → Cell n) : Poly K n := ∏ i, X (a i)

theorem termOff {a b c : Fin d → Cell n} {v : Fin d → Cell n → K}
    (hv : ∀ i, precedes (v i) (b i)) (hs : score b ≤ score a)
    (ne : footprint b ≠ footprint a)
    (ef : footprint a = footprint c) (es : score a = score c) :
    productRead v (plainWord K c) = 0 :=
  rejectWord hv (hs.trans_eq es) (fun e ↦ ne ((sameFootprint e).trans ef.symm))

theorem termAlt {a b : Fin d → Cell n} {v : Fin d → Cell n → K} (j : Fin d)
    (hv : ∀ i, precedes (v i) (a i)) (hs : score a = score b)
    (ne : ∀ i, a j ≠ b i) : productRead v (plainWord K b) = 0 :=
  rejectWord hv hs.le (fun e ↦ (lettersHit e j).elim fun i h ↦ ne i h)

def represented (L : Parent K n) (n2 : 2 ≤ n) (hd : d ≤ n) (a : Fin d → Cell n) :=
  (∀ i, a i ∈ leaders (factorSpace L)) ∧
    ∃ v : Op K n d, phi L d hd v ∈ absorbers L n2 d ∧ occursAt a v.val

theorem countFootprints {n2 : 2 ≤ n} {hd : d ≤ n} (S : Finset (Fin d → Cell n))
    (hs : ∀ a ∈ S, represented L n2 hd a) :
    (S.image footprint).card ≤ finrank K (range (sourceRead L n2 d hd)) := by
  let I := ↥(S.image footprint)
  have ex (i : I) : ∃ a ∈ S, footprint a = i.val := mem_image.mp i.property
  choose a ha ea using ex
  choose q hq hot using fun i ↦ (hs _ (ha i)).2
  have sel (i : I) (j : Fin d) : ∃ v ∈ factorSpace L, precedes v (a i j) :=
    (lead_mem _ _).mp ((hs _ (ha i)).1 j)
  choose f hf lead using sel
  let U := absorbSource L n2 d hd
  have h := triangular (fun i ↦ (⟨q i,hq i⟩ : U)) (sourceRead L n2 d hd)
    (fun i ↦ ((productRead (f i)).comp (opSpace K n d).subtype).domRestrict U)
    (fun i ↦ score (a i))
    (fun x hx i ↦ productTest L _ (hf i) x.val hx)
    (fun i ↦ (hot i).1 _ (lead i)) (by
      intro i j hz
      by_cases e : i = j
      · exact Or.inl e
      refine Or.inr (lt_of_not_ge fun hs' ↦ hz ?_)
      exact (hot j).2 _ _ (lead i) hs' (by rw [ea,ea];exact fun h' ↦ e (Subtype.ext h')))
  simpa only [I,Fintype.card_coe] using h

end PermExit1.F3
