module

public import PermR90P5Border.GridShadow

/-!
Ordered cubic polar coordinates. The physical column words need not be
sorted or distinct to control the saturation. Sorting is needed only when
sampling a subpermanent, where there are ten choices of column set.
-/

@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Cubic
open Expansion Finset Module LinearMap IsLocalRing

abbrev Triple := Fin 5 × Fin 5 × Fin 5
abbrev Query := Cell 5 × Cell 5 × Cell 5

variable {m : ℕ} {ι : Type*} {R S : Type*} [CommRing R] [CommRing S] {K : Type*} [Field K]

def probe (R : Type*) [CommRing R] : (Grid 5 → R) →ₗ[R] (Query → R) where
  toFun f q := gridD R q.2.2 (gridD R q.2.1 (gridD R q.1 f)) (fun _ => 0)
  map_add' x y := by funext q; simp
  map_smul' a x := by funext q; simp

theorem probe_apply (f : Grid 5 → R) (q : Query) :
    probe R f q = gridD R q.2.2 (gridD R q.2.1 (gridD R q.1 f)) (fun _ => 0) := rfl

theorem map_probe (φ : R →+* S) (f : Grid 5 → R) :
    (fun q => φ (probe R f q)) = probe S (fun i => φ (f i)) := by
  funext q
  rw [probe_apply,probe_apply]
  rw [← map_gridD, ← map_gridD, ← map_gridD]

def word (a b c : Cell 5 → K) (q : Query) := a q.1 * b q.2.1 * c q.2.2

def atWord (X : Fin 5 → Cell 5 → K) (j : Triple) := word (X j.1) (X j.2.1) (X j.2.2)

def cube (X : ι → Fin 5 → Cell 5 → K) :=
  Submodule.span K (Set.range (fun p : ι × Triple => atWord (X p.1) p.2))

theorem cube_rank [Fintype ι] (X : ι → Fin 5 → Cell 5 → K) :
    finrank K (cube X) ≤ Fintype.card ι * Fintype.card Triple := by
  rw [← Fintype.card_prod]
  exact finrank_range_le_card _

theorem word_mem (X : ι → Fin 5 → Cell 5 → K) (i : ι) {a b c : Cell 5 → K}
    (ha : a ∈ Submodule.span K (Set.range (X i)))
    (hb : b ∈ Submodule.span K (Set.range (X i)))
    (hc : c ∈ Submodule.span K (Set.range (X i))) : word a b c ∈ cube X := by
  induction ha using Submodule.span_induction with
  | zero =>
    rw [show word (0 : Cell 5 → K) b c = 0 by funext q; simp [word]]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [show word (x+y) b c = word x b c + word y b c by funext q; simp [word,add_mul]]
    exact Submodule.add_mem _ hx hy
  | smul t x _ hx =>
    rw [show word (t • x) b c = t • word x b c by funext q; simp [word,mul_assoc]]
    exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | zero =>
      rw [show word (X i j) 0 c = 0 by funext q; simp [word]]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [show word (X i j) (x+y) c = word (X i j) x c + word (X i j) y c by
        funext q; simp [word,mul_add,add_mul]]
      exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      rw [show word (X i j) (t • x) c = t • word (X i j) x c by
        funext q; simp [word]; ring]
      exact Submodule.smul_mem _ _ hx
    | mem x hx =>
      obtain ⟨k,rfl⟩ := hx
      induction hc using Submodule.span_induction with
      | zero =>
        rw [show word (X i j) (X i k) 0 = 0 by funext q; simp [word]]
        exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        rw [show word (X i j) (X i k) (x+y) = word (X i j) (X i k) x + word (X i j) (X i k) y by
          funext q; simp [word,mul_add]]
        exact Submodule.add_mem _ hx hy
      | smul t x _ hx =>
        rw [show word (X i j) (X i k) (t • x) = t • word (X i j) (X i k) x by
          funext q; simp [word]; ring]
        exact Submodule.smul_mem _ _ hx
      | mem x hx =>
        obtain ⟨l,rfl⟩ := hx
        exact Submodule.subset_span ⟨(i,j,k,l),rfl⟩

theorem diff_single (v : Parent K 5) (s : Finset (Fin 5)) (h : s.card = 1) (g : Cell 5) :
    gridD K g (subprodVec v s) (fun _ => 0) = 6 * ∑ j ∈ s, v j g := by
  obtain ⟨j,rfl⟩ := card_eq_one.mp h
  have he : subprodVec v {j} = linGrid (v j) := by
    funext i; simp [subprodVec,linGrid]
  rw [he]
  simp only [gridD,coe_mk,AddHom.coe_mk,diffSix,linGrid_update,sum_singleton]
  norm_num
  ring

theorem probe_subprod (v : Parent K 5) (s : Finset (Fin 5)) (h : s.card = 3) :
    probe K (subprodVec v s) =
      (216 : K) • ∑ j ∈ s, ∑ k ∈ s.erase j, ∑ l ∈ (s.erase j).erase k,
        word (v j) (v k) (v l) := by
  funext q
  rw [probe_apply,diff_subprod v s h,map_smul,map_sum,map_smul,map_sum]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have h' : (s.erase j).card = 2 := by rw [card_erase_of_mem hj,h]
  rw [map_smul,diff_subprod_two _ _ h',map_smul,map_smul,map_sum]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have h'' : ((s.erase j).erase k).card = 1 := by rw [card_erase_of_mem hk,h']
  rw [map_smul,Pi.smul_apply,smul_eq_mul,diff_single _ _ h'']
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro l _
  unfold word
  ring

/-- The relation between the physical table and the ordered graph cubics. -/
def Framed (T : Table K 5 m) (I : Finset (Fin m)) (X : ↥I → Fin 5 → Cell 5 → K) : Prop :=
  ∀ i : ↥I, ∀ j, T.L i.val j ∈ Submodule.span K (Set.range (X i))

theorem generic_probe (T : Table K 5 m) (I : Finset (Fin m)) (X : ↥I → Fin 5 → Cell 5 → K)
    (hX : Framed T I X) : genericBatch T 3 I ≤ (cube X).comap (probe K) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,s⟩,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [probe_subprod _ _ s.property]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ =>
      word_mem X i (hX i j) (hX i k) (hX i l))

theorem batch_probe (T : Table K 5 m) (O : ValuationSubring K) (I : Finset (Fin m))
    (X : ↥I → Fin 5 → Cell 5 → K) (hX : Framed T I X)
    (f : Grid 5 → ResidueField O) (hf : f ∈ batch T O 3 I) :
    probe (ResidueField O) f ∈ special O (residue O) residue_surjective (cube X) := by
  obtain ⟨v,hv,rfl⟩ := hf
  refine ⟨probe O v,?_,map_probe (residue O) v⟩
  change (fun q => O.subtype (probe O v q)) ∈ cube X
  rw [map_probe]
  exact generic_probe T I X hX hv

def pack (a : Triple) := ({a.1,a.2.1,a.2.2} : Finset (Fin 5))

def rows (q : Query) : Triple := (q.1.1,q.2.1.1,q.2.2.1)

def cols (q : Query) : Triple := (q.1.2,q.2.1.2,q.2.2.2)

def cell (swap : Bool) (r j : Fin 5) : Cell 5 :=
  if swap then (j,r) else (r,j)

def place (swap : Bool) (r j : Triple) : Query :=
  (cell swap r.1 j.1,cell swap r.2.1 j.2.1,cell swap r.2.2 j.2.2)

def take3 (s : Level 5 3) : Triple := Classical.choose (show ∃ a : Triple, pack a = s.val from by
  obtain ⟨i,j,k,_,_,_,he⟩ := card_eq_three.mp s.property
  exact ⟨(i,j,k),he.symm⟩)

theorem pack_take (s : Level 5 3) : pack (take3 s) = s.val := by
  unfold take3
  exact Classical.choose_spec (p := fun a => pack a = s.val) _

theorem pack_erase (r : Finset (Fin 5)) (a : Triple) (h : r.card = 3) :
    pack a = r ↔ a.1 ∈ r ∧ a.2.1 ∈ r.erase a.1 ∧ a.2.2 ∈ (r.erase a.1).erase a.2.1 := by
  constructor
  · intro e
    subst r
    have h₁ : a.1 ≠ a.2.1 := by
      intro h'
      simp [pack,h'] at h
      have := card_le_two (a := a.2.1) (b := a.2.2)
      omega
    have h₂ : a.1 ≠ a.2.2 := by
      intro h'
      have he : pack a = {a.2.1,a.2.2} := by
        ext; simp [pack,h']
      rw [he] at h
      have := card_le_two (a := a.2.1) (b := a.2.2)
      omega
    have h₃ : a.2.1 ≠ a.2.2 := by
      intro h'
      simp [pack,h'] at h
      have := card_le_two (a := a.1) (b := a.2.2)
      omega
    simp [pack,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃]
  · rintro ⟨hi,hj,hk⟩
    have he : ((r.erase a.1).erase a.2.1).erase a.2.2 = ∅ :=
      card_eq_zero.mp (by rw [card_erase_of_mem hk,card_erase_of_mem hj,card_erase_of_mem hi,h])
    calc
      _ = insert a.1 (insert a.2.1 (insert a.2.2 (((r.erase a.1).erase a.2.1).erase a.2.2))) :=
        by rw [he]; rfl
      _ = _ := by rw [insert_erase hk,insert_erase hj,insert_erase hi]

theorem boardVec_empty (K : Type*) [Field K] (i : Grid 5) :
    boardVec K ∅ ∅ i = 1 := by
  rw [boardVec,sum_eq_single_of_mem (Equiv.refl _) (mem_univ _)]
  · simp
  · intro f _ h
    exact (h (Subsingleton.elim _ _)).elim

theorem probe_front (K : Type*) [Field K] (p : Boards 5 3) (q : Query) :
    probe K (frontVec K p) q =
      if pack (rows q) = p.1.val ∧ pack (cols q) = p.2.val then 216 else 0 := by
  split
  · rename_i hp
    obtain ⟨h₁,h₂,h₃⟩ := (pack_erase _ _ p.1.property).mp hp.1
    obtain ⟨k₁,k₂,k₃⟩ := (pack_erase _ _ p.2.property).mp hp.2
    simp only [rows] at h₁ h₂ h₃
    simp only [cols] at k₁ k₂ k₃
    have hr : ((p.1.val.erase q.1.1).erase q.2.1.1).erase q.2.2.1 = ∅ :=
      card_eq_zero.mp (by
        rw [card_erase_of_mem h₃,card_erase_of_mem h₂,card_erase_of_mem h₁,p.1.property])
    have hc : ((p.2.val.erase q.1.2).erase q.2.1.2).erase q.2.2.2 = ∅ :=
      card_eq_zero.mp (by
        rw [card_erase_of_mem k₃,card_erase_of_mem k₂,card_erase_of_mem k₁,p.2.property])
    rw [probe_apply,frontVec,diff_board,ite_eq_left ⟨h₁,k₁⟩,
      map_smul,diff_board,ite_eq_left ⟨h₂,k₂⟩,
      map_smul,map_smul,diff_board,ite_eq_left ⟨h₃,k₃⟩,hr,hc]
    norm_num [boardVec_empty]
  · rename_i hn
    rw [probe_apply,frontVec,diff_board]
    split
    · rename_i h
      rw [map_smul,diff_board]
      split
      · rename_i h'
        rw [map_smul,map_smul,diff_board]
        split
        · rename_i h''
          exact (hn ⟨(pack_erase _ _ p.1.property).mpr ⟨h.1,h'.1,h''.1⟩,
            (pack_erase _ _ p.2.property).mpr ⟨h.2,h'.2,h''.2⟩⟩).elim
        · simp
      · simp
    · simp

def orient (swap : Bool) (b : Boards 5 3) : Boards 5 3 :=
  if swap then b.swap else b

theorem orient_twice (swap : Bool) (b : Boards 5 3) : orient swap (orient swap b) = b := by
  cases swap <;> rfl

def readout (K : Type*) [Field K] (swap : Bool) : (Grid 5 → K) →ₗ[K] (Boards 5 3 → K) where
  toFun f p := probe K f (place swap (take3 p.1) (take3 p.2))
  map_add' x y := by funext p; simp
  map_smul' a x := by funext p; simp

theorem readout_front (K : Type*) [Field K] (swap : Bool) (p b : Boards 5 3) :
    readout K swap (frontVec K b) p = if orient swap p = b then 216 else 0 := by
  change probe K _ _ = _
  rw [probe_front]
  congr 1
  apply propext
  have hc (s t : Level 5 3) : pack (take3 s) = t.val ↔ s = t := by
    rw [pack_take,Subtype.ext_iff]
  cases swap <;>
    simp only [place,cell,rows,cols,orient,Bool.false_eq_true,↓reduceIte,Prod.swap,
      Prod.ext_iff]
  · exact and_congr (hc _ _) (hc _ _)
  · exact and_congr (hc _ _) (hc _ _)

theorem readout_expansion (K : Type*) [Field K] (swap : Bool) (x : Boards 5 3 → K) (p : Boards 5 3) :
    readout K swap (Heads.expansion K 3 x) p = x (orient swap p) * 216 := by
  simp only [Heads.expansion,Fintype.linearCombination_apply,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,readout_front,mul_ite,mul_zero]
  simp

theorem readout_detect [CharZero K] (swap : Bool) (f : Grid 5 → K)
    (hf : f ∈ polarW K 5 3) (hz : readout K swap f = 0) : f = 0 := by
  rw [polarW,← Fintype.range_linearCombination] at hf
  obtain ⟨x,rfl⟩ := hf
  have hx : x = 0 := by
    funext p
    have hp := readout_expansion K swap x (orient swap p)
    unfold Heads.expansion at hp
    rw [hz,Pi.zero_apply,orient_twice] at hp
    exact (mul_eq_zero.mp hp.symm).resolve_right (by norm_num)
  rw [hx,map_zero]

theorem repeated_zero (K : Type*) [Field K] (swap : Bool) (f : Grid 5 → K)
    (hf : f ∈ polarW K 5 3) (a z : Fin 5) (j : Triple) :
    probe K f (place swap (a,a,z) j) = 0 := by
  rw [polarW,← Fintype.range_linearCombination] at hf
  obtain ⟨x,rfl⟩ := hf
  simp only [Fintype.linearCombination_apply,map_sum,map_smul,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,probe_front]
  apply sum_eq_zero
  intro p _
  have hn (s : Level 5 3) : pack (a,a,z) ≠ s.val := by
    intro h
    have h' := s.property
    rw [← h] at h'
    simp [pack] at h'
    have := card_le_two (a := a) (b := z)
    omega
  rw [ite_eq_right, mul_zero]
  cases swap
  · exact fun h => hn _ h.1
  · exact fun h => hn _ h.2

end PermR90P5Border.Bridge.Cubic

