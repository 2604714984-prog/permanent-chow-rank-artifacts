module
public import PermAllN.Wave93.EightClosure

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

def Thin (P : Parent K n) := ∀ j, finrank K (X P j) ≤ 1
def Power (P : Parent K n) := ∃ v : Cell n → K, ∃ d : Fin n → K, ∀ i, P i = d i • v

theorem power_thin {P : Parent K n} (hp : Power P) : Thin P := by
  obtain ⟨v,d,hd⟩ := hp
  intro j
  let z : Layer K (Fin n) j := fun S => ∏ i ∈ S.val, d i
  let f := (LinearMap.id : K →ₗ[K] K).smulRight z
  have h : X P j ≤ LinearMap.range f := by
    rintro _ ⟨D,rfl⟩
    refine ⟨MvPolynomial.constantCoeff (act D.val ((linear K n v).val ^ j)),?_⟩
    funext S
    change _ * z S = slotMap P D.val S.val
    have he : (subprod P S.val).val = z S • (linear K n v).val ^ j := by
      simp only [subprod,hd,map_smul,Submodule.coe_smul_of_tower,z,
        Finset.prod_smul,prod_const,S.property]
    rw [slotMap_apply,he,map_smul,MvPolynomial.constantCoeff_smul,smul_eq_mul,mul_comm]; rfl
  exact (Submodule.finrank_mono h).trans ((finrank_range_le _).trans_eq (finrank_self K))

variable [Fintype I] {L : I → Parent K n}

theorem thin_cap (P : Finset I) (hp : ∀ i ∈ P, Thin (L i)) (j : ℕ) :
    a L P j ≤ P.card := by
  let U := (W L j).map (project P)
  let f : (∀ i : P, X (L i) j) →ₗ[K] Ambient K P n j :=
    LinearMap.pi fun i => (X (L i) j).subtype.comp (LinearMap.proj i)
  have h : U ≤ LinearMap.range f := by
    rintro _ ⟨_,⟨D,rfl⟩,rfl⟩
    exact ⟨fun i => ⟨_,⟨D,rfl⟩⟩,rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply (finrank_range_le f).trans
  rw [Module.finrank_pi_fintype]
  exact (sum_le_sum (s := (univ : Finset P)) (fun i _ => hp i i.property j)).trans (by simp)

variable [DecidableEq I]

theorem killed_inj {V : Type*} [AddCommGroup V] [Module K V]
    (P : Finset I) (U : Submodule K (I → V)) :
    Function.Injective ((project (univ \ P)).domRestrict (killed U P)) := by
  intro x y he
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ P
  · rw [x.property.2 i hi,y.property.2 i hi]
  exact congrFun he ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩

theorem killed_dim {V : Type*} [AddCommGroup V] [Module K V]
    (P : Finset I) (U : Submodule K (I → V)) :
    finrank K ((killed U P).map (project (univ \ P))) = finrank K (killed U P) := by
  rw [← range_domRestrict,finrank_range_of_inj (killed_inj P U)]

variable {w : I → K}

theorem killed_ortho (h : TrueTable w L) (P : Finset I) {k : ℕ} (hk : k ≤ n) :
    let S := univ \ P
    let u := fun i : S => w i
    ((killed (M L k) P).map (project S)).map (pairing u hk) ≤
      ((killed (W L (n-k)) P).map (project S)).dualAnnihilator := by
  intro S u
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨y,hy,rfl⟩
  have he := ((W L (n-k)).mem_dualAnnihilator _).mp (orthogonal h hk
    ⟨x,hx.1,rfl⟩) y hy.1
  let f := fun i => w i * PermExit1.top hk (x i) (y i)
  change ∑ i : S, f i = 0
  rw [← sum_subtype S (fun i => Iff.rfl) f]
  apply Eq.trans _ (show ∑ i, f i = 0 from he)
  refine sum_subset (subset_univ _) fun i hi hn => ?_
  have hi' : i ∈ P := by by_contra e; exact hn (mem_sdiff.mpr ⟨hi,e⟩)
  simp [f,hx.2 i hi']

theorem thin_pair [CharZero K] (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (P : Finset I)
    (hp : ∀ i ∈ P, Thin (L i)) {k l : ℕ} (hk : k+l=n) :
    width L k + width L l ≤ (univ \ P).card * n.choose k + 2*P.card + n.choose k ^ 2 := by
  have hkn : k ≤ n := by omega
  obtain rfl : l = n-k := by omega
  let S := univ \ P
  let u := fun i : S => w i
  let V := (killed (W L (n-k)) P).map (project S)
  have hh := Submodule.finrank_mono (killed_ortho h P hkn)
  rw [dim_map (pairing_inj (show ∀ i, u i ≠ 0 from fun i => hw i) hkn),
      killed_dim] at hh
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [ambient_dim,Nat.choose_symm hkn,Fintype.card_coe] at he
  have hd : finrank K V = tailW L P (n-k) := killed_dim P _
  have ht : tailM L P k + tailW L P (n-k) ≤ S.card * n.choose k := by
    change tailM L P k ≤ finrank K V.dualAnnihilator at hh
    omega
  have := prefix_equations h P k
  have := prefix_equations h P (n-k)
  have := thin_cap P hp k
  have := thin_cap P hp (n-k)
  have := (prefix_order L P k).1
  change _ ≤ S.card * _ + _ + _
  omega

end PermAllN.Wave93
