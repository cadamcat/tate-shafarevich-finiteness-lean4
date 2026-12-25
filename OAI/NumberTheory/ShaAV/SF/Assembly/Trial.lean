-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Terminal.Winnable
public import OAI.NumberTheory.ShaAV.SF.Layout
public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface

/- Modified from ShaFiniteness.Assembly.Trial; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

/-- Testing dimensions. -/
structure DimensionsV (u : ParamV) (n k : ℕ) : Prop where
  blocks : (n : ℝ) = (u.Y : ℝ) ^ 40
  digits : (k : ℝ) = u.steps

/-- Target merit (includes n factor). -/
def targetV (u : ParamV) : ℝ := (u.Y : ℝ) ^ 31

def multiplierV (u : ParamV) : ℝ := u.P * u.L / √u.h

/-- Extra shrinkage compared to the unit signal, paying for unclip tails. -/
def shrinkV (u : ParamV) : ℝ := 1 / (u.Y : ℝ) ^ 4

def normerV (u : ParamV) : ℝ := shrinkV u * (√u.g)⁻¹

lemma normer_posV {u : ParamV} : 0 < normerV u := by (set_option backward.isDefEq.respectTransparency false in
                                                      let q3 : ℝ := Nat.cast u.base.t
                                                      have q7 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q3)
                                                      have q8 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q3)) :) _ q7
                                                      have q9 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast (Param.r u.base)))) _ q8
                                                      have q10 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q3) :)
                                                      have q11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q3)) _ q10
                                                      have q12 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (Nat.cast (Param.r u.base)))) _ q11
                                                      have q18 := fun (q2 : (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q3) = Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q3 :)) (q4 : (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0 ^ q3) ≤ Real.log (Nat.cast (Param.r u.base)) :)) (q5 : 0 < Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q3) =>
                                                        have q13 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q9 q12 (HeckeWeil.Money.flipEq _ _ q2) :); have q14 := (HeckeWeil.Money.stepLL _ _ _ q13 (@HeckeWeil.Money.payLe 1 _ _ _ _ _ q12
                                                        (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)) q4) :); have q17 := (fun (q6 : Real.log (Nat.cast (Param.r u.base)) ≤ 0) =>
                                                        have q15 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ _ q8) q5)
                                                        (@HeckeWeil.Money.payLe 1 _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)) (@HeckeWeil.Money.payZero 1 _) q6) :); (HeckeWeil.Money.crash _
                                                        (HeckeWeil.Money.stepLT _ _ _ q14 q15) :) :); (HeckeWeil.Money.refuteLe _ _ q17 :)
                                                      have q19 := HeckeWeil.Money.DB.rpPos _ q3 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                      have q20 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
                                                      have q21 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _)
                                                        (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q3 q3 (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q3)))
                                                      have q22 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q20 q21) (Param.r_eq u.base)
                                                      have q23 := HeckeWeil.Money.DB.logPosLe _ _ q19 (HeckeWeil.Money.flipEq _ _ q22)
                                                      have q32 := fun (q24 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q25 : HeckeWeil.Money.scale 10000 (Real.log
                                                        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q27 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                        (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q24 :); have q28 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                        (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                        (@HeckeWeil.Money.payLeaf 0 48045692 _))) q25 :); have q31 := (fun (q26 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q29 := (HeckeWeil.Money.stepTL _ _ _ q28
                                                        (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q26) :);
                                                        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q27 q29) :) :); (HeckeWeil.Money.refuteLe _ _ q31 :)
                                                      have q33 := HeckeWeil.Money.protectCut _ q32 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                      have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                      have q35 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                        (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                      have q36 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q35
                                                      have q37 := HeckeWeil.Money.NormLemma.tr _ _ _ q36 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                      have q38 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q37
                                                      have q39 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q38) (HeckeWeil.Money.NormLemma.rr q3)
                                                      have q40 := HeckeWeil.Money.Translate.yes _ _ q39 (Param.t_big u.base)
                                                      have q41 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q40
                                                      have q42 := HeckeWeil.Money.protectCut _ q18 (@HeckeWeil.Money.DB.rpLog _ q3 _ (@HeckeWeil.Money.NormLemma.ticomm q3 _) (@HeckeWeil.Money.relax _ _
                                                        (@HeckeWeil.Money.NormLemma.qp_pos 1 0))) q23 (HeckeWeil.Money.DB.mulPP _ _ q33 q41)
                                                      have q43 := HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.steps u))
                                                      have q44 := HeckeWeil.Money.Translate.n_le _ _ 1 _ (HeckeWeil.Money.NormLemma.qp_nat 0) q43
                                                      have q45 := HeckeWeil.Money.Translate.yes _ _ q44 (And.left (ParamV.steps_bounds u))
                                                      have q46 := HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q45
                                                      have q47 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast (ParamV.steps u)) (Real.log (Nat.cast (Param.r u.base)))
                                                      have q48 := HeckeWeil.Money.Translate.r_eq _ (Nat.cast (ParamV.steps u) * ParamV.h u) _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.g u)) q47
                                                      have q49 := HeckeWeil.Money.Translate.yes _ _ q48 (ParamV.g_eq u)
                                                      have q50 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.mulPP _ _ q42 q46) (HeckeWeil.Money.flipEq _ _ q49)
                                                      have q55 := fun (q51 : √(ParamV.g u) ≤ 0) => have q54 := (fun (q52 : 0 < ParamV.g u) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.sqrtP _ q52) q51 :);
                                                        (HeckeWeil.Money.refuteLt _ _ q54 :)
                                                      let q57 := (√(ParamV.g u))⁻¹
                                                      have q61 := fun (q56 : q57 ≤ 0) => have q60 := (fun (q58 : 0 < √(ParamV.g u)) => have q59 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame (√(ParamV.g u))) q58 :);
                                                        (HeckeWeil.Money.absurdLt _ _ q59 q56 :) :); (HeckeWeil.Money.refuteLt _ _ q60 :)
                                                      let q63 : ℝ := Nat.cast u.Y
                                                      let q64 := (q63 ^ 4)⁻¹
                                                      have q69 := fun (q62 : q57 * q64 ≤ 0) (q65 : 0 < q64) => have q68 := (fun (q66 : 0 < q57) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q66 q65) q62 :);
                                                        (HeckeWeil.Money.refuteLt _ _ q68 :)
                                                      have q70 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q63) (HeckeWeil.Money.NormLemma.qp_nat 3)
                                                      have q71 := HeckeWeil.Money.NormLemma.tr _ _ _ q70 (HeckeWeil.Money.NormLemma.rpnat q63 3)
                                                      have q72 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q63 4) q71
                                                      have q73 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q72)
                                                      have q74 := HeckeWeil.Money.NormLemma.tr _ _ _ q73 (HeckeWeil.Money.NormLemma.ti1' q64)
                                                      have q75 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 (q63 ^ 4 :)) q74
                                                      have q76 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q75 (HeckeWeil.Money.NormLemma.rr q57)
                                                      have q77 := HeckeWeil.Money.NormLemma.tr _ _ _ q76 (HeckeWeil.Money.NormLemma.ticomm q64 q57)
                                                      have q78 := HeckeWeil.Money.Translate.r_lt _ (normerV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q77
                                                      have q80 := HeckeWeil.Money.DB.evenPos _ 4 (@HeckeWeil.Money.stepTL _ _ q63 (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q63 _ q63
                                                        (HeckeWeil.Money.NormLemma.co Real.exp _ _ q38) (HeckeWeil.Money.NormLemma.rr q63)) (@ParamV.y_big u)))
                                                      have q81 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame (q63 ^ 4 :)) q80
                                                      have q84 := fun (q1 : ¬0 < normerV u) => have q79 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q78 q1) :); have q82 := (HeckeWeil.Money.protectCut _ q61
                                                        (HeckeWeil.Money.protectCut _ q69 q79 q81) :); (HeckeWeil.Money.badPair _ _ q50 (HeckeWeil.Money.protectCut _ q55 q82) :)
                                                      exact Classical.byContradiction q84)

section

variable (u : ParamV) (n k : ℕ)

/-- Marker word: full packet contents, one packet per step. -/
abbrev WordV := Step n k → (u.Box × u.Γ) × Fin u.r

/-- Alphabet of the joint tag reading a_v. -/
abbrev TagsV := Step n k → u.Γ

variable {u n k}

def tagsV (q : Fin u.d → u.Γ) (e : Fin u.d → ℤ) (w : WordV u n k) : TagsV u n k :=
  fun step => tagV q e (w step).1.1 (w step).1.2 (w step).2

def offsetV (τ : Fin k → u.Γ) (step : Step n k) (ℓ : Bool)
    (f : u.Box → u.Γ) (w : WordV u n k) : u.Γ :=
  f (w step).1.1 + (if ℓ then ((w step).2 : ℕ) • τ step.2 else 0)

def movesV (l : LayoutV u (WordV u n k)) (τ : Fin k → u.Γ) : Moves n k :=
  fun step ℓ => range fun f => l.shift (offsetV τ step ℓ f)

end

variable [FlagTheory.{1}] {u : ParamV} {n k : ℕ}
  {V B : Type} [Fintype V] {w : V → ℝ}

def testRV (s : Site w B) (q : V → Fin u.d → u.Γ)
    (l : LayoutV u (WordV u n k)) (e : Fin u.d → ℤ) (v : V) : s.X :=
  dil (multiplierV u) (s.meter.read (tagsV (q v) e ∘ l.mark))

def signalV (s : Site w B) {M : Type} (l : LayoutV u M) : s.X :=
  dil (normerV u) (s.meter.read l.y)

/-- Simultaneous availability on this site (at all edges, for an entire batch at once). -/
def ReadyV (s : Site w B) (q : V → Fin u.d → u.Γ)
    (bill : ℚ → (B → ℝ) → ℝ) : Prop :=
  ∀ n k, DimensionsV u n k →
  ∀ (l : LayoutV u (WordV u n k)) (τ : Fin k → u.Γ) (e : Fin u.d → ℤ),
    IsEdgeV e → (∀ v, Balanced (tagsV (q v) e ∘ l.mark)) →
      Winnable s.meter (movesV l τ) (signalV s l)
        (s.leaf (testRV s q l e)) (fun a => bill a s.budget ≤ 21) (targetV u)

end Assembly
end OAI.NumberTheory.ShaFiniteness
