module
public import PermExit1P1.SeriesBound

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N D j n q : ℕ} {c p l B : ℝ}

theorem frameEstimate (hn : 0 < N) (hq : q ≤ N) (hN : N ≤ 2*n)
    (hl : 4 < l) (hlog : log n ≤ l) (hp : l ≤ p) (hp' : p ≤ 4*l)
    {f : Signs N → ℂ} (hf : LBound (4*l) B f) :
    schatten p (frameMap N q f) ≤ exp 2 * B := by
  have ht : 0 < p := by linarith
  have h : LBound p B f := FinMoment.mono hf ht hp'
  have ha := (fixedWeight hn hq (by linarith : 2 ≤ p) f).2.2.2.2.1
  refine ha.trans (mul_le_mul (frameFactor hn hN (by linarith) (hlog.trans hp))
    (h.lp ht) ?_ (exp_pos _).le)
  unfold signLp atom; positivity

theorem schattenDown (hq : q ≤ N) (hl : 0 < l) (hp : l ≤ p) (A : LayerOp N q) :
    schatten l A ≤ schatten p A := by
  have ht := hl.trans_le hp
  have h (i) : 0 ≤ sqEig A i := (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
  have hk : (0:ℝ) < Fintype.card (Slice N q) := by rw [sliceCard]; exact_mod_cast Nat.choose_pos hq
  let : Nonempty (Slice N q) := Fintype.card_pos_iff.mp (by exact_mod_cast hk)
  have hh (r : ℝ) (hr : 0 < r) :
      schatten r A ^ r = (∑ i, (sqEig A i)^(r/2))/(Fintype.card (Slice N q):ℝ) := by
    rw [schatten,← Real.rpow_mul (div_nonneg (sum_nonneg fun i _ =>
      rpow_nonneg (h i) _) hk.le),one_div,inv_mul_cancel₀ hr.ne',Real.rpow_one]
  have hm : FinMoment (p/2) ((schatten p A)^2) (sqEig A) := by
    refine ⟨sq_nonneg _,h,?_⟩
    rw [← Real.rpow_natCast_mul (schattenPos ..),Nat.cast_ofNat,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),hh p ht,mul_div_cancel₀ _ hk.ne']
  have hb := (hm.mono (by positivity : 0 < l/2) (by linarith)).2.2
  rw [← Real.rpow_natCast_mul (schattenPos ..),Nat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_comm _ (_ ^ l)] at hb
  rw [← Real.rpow_le_rpow_iff (schattenPos ..) (schattenPos ..) hl,hh l hl,div_le_iff₀ hk]
  exact hb

theorem frameAdjoint (hn : 0 < N) (hq : q ≤ N) (f : Signs N → ℂ) :
    (frameMap N q f)ᴴ = frameMap N q (fun e => star (f e)) := by
  have hp : (q:ℝ)/N ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hq)⟩
  simp only [frameMap,LinearMap.coe_mk,AddHom.coe_mk,representation,conjTranspose_sum,
    conjTranspose_smul,(fun e => (restrictPositive (q := q) hp e).1.eq)]

def tPrice (D : ℕ) (c : ℝ) := exp 2 * (seriesCost D * baseCost D c + zeroCost D D)
def xPrice (D : ℕ) (c : ℝ) := exp 2 * (seriesCost D * gainCost D c + 2*zeroCost D D)
def tailPrice (D : ℕ) (c : ℝ) := exp 2 * (seriesCost D * gainCost D c)

namespace SpectralData
variable (S : SpectralData N D j c)

theorem tFrame (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (hq : q = j ∨ q = j+D)
    (hN : N ≤ 2*n) (hl : 4 < l) (hlog : log n ≤ l) (hu : l ≤ N)
    (hp : l ≤ p) (hp' : p ≤ 4*l) :
    schatten p (1-onLayer q S.T) ≤ tPrice D c * beta N l := by
  have hn : 0 < N := S.degree.1.trans S.degree.2
  obtain ⟨hb,hb',hh⟩ := betaSmall hn hl hu
  let b := S.tCoef q 0 0 * S.Q.trace
  let f := seriesForm S.Q (dropLow (S.tCoef q))
  have he : 1-onLayer q S.T = frameMap N q (fun e => -1*f e + (1-b)) := by
    change _ = frameMap N q ((-1:ℂ) • f + (fun _ => 1-b))
    rw [map_add,map_smul,frameOne,sub_smul,one_smul,neg_one_smul,← S.frameT,
      S.lowSeries]
    unfold b f
    abel
  rw [he]
  refine (frameEstimate hn (by omega : q ≤ N) hN hl hlog hp hp'
    (((S.tSeries lo hi hq hl hu).scale (-1)).add (LBound.const _ (1-b)) (by linarith))).trans ?_
  rw [norm_neg,norm_one,one_mul,tPrice,mul_assoc (exp 2),add_mul,mul_assoc (seriesCost D)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply add_le_add le_rfl
  rw [norm_sub_rev]
  exact (S.tZero lo hi hq).trans (by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (hh.trans (pow_le_of_le_one hb.le hb' (by norm_num)))
      (zeroCostNonneg ..))

theorem xFrame (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (hN : N ≤ 2*n)
    (hl : 4 < l) (hlog : log n ≤ l) (hu : l ≤ N) :
    schatten (2*l) S.exchangeTermᴴ ≤ xPrice D c * (alpha N j l*beta N l) := by
  have hn : 0 < N := S.degree.1.trans S.degree.2
  obtain ⟨hb,_,hh⟩ := betaSmall hn hl hu
  let f := seriesForm S.Q (dropLow S.xCoef)
  have he : S.exchangeTerm = frameMap N j (fun e => f e + S.exchangeZero) := by
    change S.exchangeTerm = frameMap N j (f + fun _ => S.exchangeZero)
    rw [map_add,frameOne,← S.frameX,S.lowSeries,S.zeroX]
  rw [he,frameAdjoint hn (by omega)]
  have h := (S.xSeries lo hi hl hu).add (LBound.const _ S.exchangeZero) (by linarith)
  have ht : LBound (4*l) (seriesCost D * (gainCost D c * (alpha N j l * beta N l)) +
      ‖S.exchangeZero‖) (fun e => star (f e + S.exchangeZero)) := by
    unfold LBound
    simp only [norm_star]
    exact h
  refine (frameEstimate hn (by omega : j ≤ N) hN hl hlog (by linarith : l ≤ 2*l)
    (by linarith) ht).trans ?_
  rw [xPrice,mul_assoc (exp 2),add_mul,mul_assoc (seriesCost D)]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ((S.constantTerm lo hi).1.trans ?_))
    (exp_pos _).le
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hh.trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (alphaDom hn j l).1 hb.le))
    (mul_nonneg (by norm_num) (zeroCostNonneg ..))

theorem tailFrame (lo : N ≤ 3*j) (hi : 3*(j+D) ≤ 2*N) (hN : N ≤ 2*n)
    (hl : 4 < l) (hlog : log n ≤ l) (hu : l ≤ N) :
    schatten (2*l) (S.remainder ((j:ℝ)/N) S.actualG S.exchangeZero) ≤
      tailPrice D c * (alpha N j l * beta N l^2) := by
  have hn : 0 < N := S.degree.1.trans S.degree.2
  rw [S.actualRemainder,tailPrice,mul_assoc (exp 2),mul_assoc (seriesCost D)]
  exact frameEstimate hn (by omega) hN hl hlog (by linarith) (by linarith) (S.tailSeries lo hi hl hu)

end SpectralData

end Perm86.P1
