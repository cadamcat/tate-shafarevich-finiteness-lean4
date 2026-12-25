-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Beacon
public import OAI.NumberTheory.ShaAV.SF.Activation.Splice
public import OAI.NumberTheory.ShaAV.SF.Switches
import OAI.NumberTheory.ShaAV.SF.Activation.Filler

/- Modified from ShaFiniteness.Activation.Shift; see also credits in ShaFiniteness. -/

/-!
# From torsion approximation to shift

Use the two paths on every active branch where the event really gives a
torsion hit. Splice across the whole bar, padding the exceptions
with trivial paths; they are already allowed for in the endpoint
estimate. Inactive branches can also use trivial paths, by
`SpecsV.inactive` and the dummy provision in that estimate.
The result is a shift up to a reading-dependent correction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

variable {c w N} {J : ArchKitV d.arena} {s : SwitchV d.arena c.M}
  {T : d.script.Bop} {m : FinEmb d.K d.arena.p}
local notation "iris" => Board.Eye.iris (c.day m)
local notation "π" => permV d c.l

private def raw (s : SwitchV d.arena c.M) (t : u.Index → u.Γ) (x) :=
  -(∑ i, s.β i x • t i)

private lemma branch (spec : SpecsV w J c.l s T) (σ) (good : Prop) (f)
    (hit : good → s.CanShift m σ (c.key m σ) f) :
    ∃ X U G V g, ∃ a : c.α → u.Γ,
      Eligible d.n c.l.safe X ∧ OnPort w.pool X ∧
      CloseV w J c.l s (T σ) U ∧ At (d.script.emb m σ) U ∧
      CloseV w J c.l s X G ∧ At (d.script.emb m σ) G ∧
      TranslateV w (d.script.emb m σ) V ∧
      (Op.mask (lowRows w.probe (Jets.band d.n (scale c.q))) *
        (V * U - G * V)).DivAt d.n (d.script.emb m σ) (10 * scale c.q * u.P) ∧
      g ∈ c.l.safe ∧
      c.l.shift f * π σ = g * c.l.shift (a ∘ c.key m σ) ∧
      (good → c.EndMove w J s σ X g) := by
  have πs : π σ ∈ c.l.safe := by
    intro x
    unfold permV
    split <;> simp
  have sh (f) : c.l.shift f ∈ c.l.safe := fun x => c.l.mark_shift f x
  by_cases h : good ∧ σ ∈ d.arena.active
  · obtain ⟨t,tHit,χ,e⟩ := hit h.1 h.2
    obtain ⟨X,U,G,V,x,_,p,u₁,q,u₂,a,b⟩ := spec.bridge m σ t tHit
    refine ⟨X,U,G,V, π σ * c.l.shift (raw s t), (d.arena.action σ).symm ∘ χ,
      x.eligible, x.onPool, p,u₁,q,u₂,a,b,c.l.safe.mul_mem πs (sh _),
      ?_, fun _ => .inl ⟨t,x,rfl⟩⟩
    rw [permV, if_pos h.2]
    rw [mul_assoc, ← c.l.shift_add, c.l.perm_mul_shift]
    congr 2
    funext i
    simp only [Function.comp_apply, Pi.add_apply, map_add, AddEquiv.apply_symm_apply]
    exact e i
  · have el := spec.eligible σ
    have pool := spec.onPool σ
    have p := CloseV.refl (J := J) (S := s) el pool.triV
    have k := spec.atP σ (d.script.emb m σ)
    refine ⟨T σ,T σ,T σ,1, _, fun _ => 0, el,pool,p,k,p,k,.one,
      by simp, c.l.safe.mul_mem (sh f) πs,
      (by change _ = _ * c.l.shift 0; simp), fun g => ?_⟩
    have hn : σ ∉ d.arena.active := fun ha => h ⟨g,ha⟩
    rw [spec.inactive σ hn, permV, if_neg hn, c.l.inv_dummyGate]
    exact .inr ⟨rfl, f, rfl⟩

set_option maxHeartbeats 4000000 in
lemma iris_small {x y : c.Flag} (h : dist x y ≤ √(scale c.q) / u.L ^ (0.04:ℝ)) :
    dist (iris x) (iris y) ≤ c.mist := by
  refine le_of_sq_le_sq (((c.day m).dist_sq ..).trans ?_) (by (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1 qi2
                                                               let q2 : ℝ := Nat.cast (Param.r u.base)
                                                               let q3 := Real.log q2
                                                               let q4 := HeckeWeil.Money.scale 0 q3
                                                               let q5 := HeckeWeil.Money.NormLemma.qp 99 0 * q3
                                                               let q6 := HeckeWeil.Money.scale 1 q5
                                                               let q7 := q6 + HeckeWeil.Money.scale 100 (Real.log 1)
                                                               let q8 := HeckeWeil.Money.scale 2 q5
                                                               let q9 := q8 + HeckeWeil.Money.scale 100 (Real.log 1)
                                                               let q10 := q4 + q9
                                                               have q11 := HeckeWeil.Money.payScale 1 1 (q4 + q7) q10 q5 (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                                               have q12 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulScale 99 0 q3)
                                                               have q13 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 100 _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 100 _))) q11 q12
                                                               have q14 := HeckeWeil.Money.payRight _ _ _ q8 _ (HeckeWeil.Money.payLeaf 100 100 (Real.log 1))
                                                               let q15 := q8 + HeckeWeil.Money.scale 200 (Real.log 1)
                                                               have q16 := HeckeWeil.Money.payRight 100 q9 q15 q4 (Real.log 1) q14
                                                               have q17 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payZero 100 q10) q16 (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                               let q19 := q5 ^ HeckeWeil.Money.NormLemma.qp 2 99
                                                               have q23 := fun (q18 : q19 < 0) => have q22 := (fun (q20 : 0 ≤ q5) => have q21 := (HeckeWeil.Money.DB.rpNN _ (HeckeWeil.Money.NormLemma.qp 2 99) q20 :);
                                                                 (HeckeWeil.Money.absurdLe _ _ q21 q18 :) :); (HeckeWeil.Money.refuteLe _ _ q22 :)
                                                               let q25 := q19⁻¹
                                                               have q29 := fun (q24 : q25 < 0) => have q28 := (fun (q26 : 0 ≤ q19) => have q27 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q19) q26 :);
                                                                 (HeckeWeil.Money.absurdLe _ _ q27 q24 :) :); (HeckeWeil.Money.refuteLe _ _ q28 :)
                                                               let q31 := scale c.q
                                                               let q32 := ParamV.P u * q31
                                                               have q37 := fun (q30 : q25 * √q32 < 0) (q33 : 0 ≤ √q32) => have q36 := (fun (q34 : 0 ≤ q25) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.DB.mulNN q25 _ q34 q33) q30 :);
                                                                 (HeckeWeil.Money.refuteLe _ _ q36 :)
                                                               have q38 := HeckeWeil.Money.NormLemma.ticomm q31 (ParamV.P u)
                                                               have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                               have q40 := (by norm_num : (@Eq ℝ (Nat.cast 3 / 10 ^ 2) (Nat.cast 3 * (10 ^ 2)⁻¹) :))
                                                               have q41 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                               have q42 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
                                                               have q43 := HeckeWeil.Money.NormLemma.tr _ _ _ q42 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
                                                               have q44 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q41 q43)
                                                               have q45 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q44) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
                                                               have q46 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) q45
                                                               have q47 := HeckeWeil.Money.NormLemma.qp_mul 2 0 0 99 2 99 rfl
                                                               have q48 := HeckeWeil.Money.NormLemma.tr _ _ _ q40 (HeckeWeil.Money.NormLemma.tr _ _ _ q46 q47)
                                                               have q49 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 3 2) q48
                                                               have q50 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q5 (@HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _ (@HeckeWeil.Money.NormLemma.rr q3)
                                                                 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q3 _)) q49
                                                               have q51 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.sqrt _ _ q38) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q50)
                                                               have q52 := HeckeWeil.Money.NormLemma.tr _ _ _ q51 (@HeckeWeil.Money.NormLemma.ticomm _ q25)
                                                               have q53 := HeckeWeil.Money.Translate.rdiv (√(q31 * ParamV.P u)) (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)
                                                               have q54 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ (√(q31 * ParamV.P u)) (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q3 * 100) 0.03))) _ q53 q52
                                                               have q55 := HeckeWeil.Money.Translate.r_le _ (mist c) _ _ (HeckeWeil.Money.NormLemma.rr 0) q54
                                                               have q59 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 200 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 1 1 q5)
                                                               let q60 := q6 + HeckeWeil.Money.scale 200 (Real.log 1)
                                                               have q62 := HeckeWeil.Money.payRight _ _ _ q6 _ (HeckeWeil.Money.payLeaf 100 100 (Real.log 1))
                                                               have q63 := HeckeWeil.Money.payRight 100 q7 q60 q4 (Real.log 1) q62
                                                               have q64 := HeckeWeil.Money.payLeft _ _ _ q7 _ (HeckeWeil.Money.payLeaf 0 100 q3)
                                                               have q65 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q2)
                                                               have q71 := fun (q66 : q3 < 0) (q67 : 0 ≤ q2) => have q70 := (fun (q68 : q2 ≤ 0) => have q69 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.logZero _ q67 q68) :);
                                                                 (HeckeWeil.Money.badPair _ _ q66 q69 :) :); (HeckeWeil.Money.refuteLe _ _ q70 :)
                                                               have q76 := fun (q72 : q5 < 0) => have q75 := (fun (q73 : 0 ≤ q3) => have q74 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q3) q73 :);
                                                                 (HeckeWeil.Money.absurdLe _ _ q74 q72 :) :); (HeckeWeil.Money.refuteLe _ _ q75 :)
                                                               have q77 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q2)
                                                               have q82 := fun (q1 : ¬0 ≤ mist c) => have q56 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q55 q1) :); have q57 := (HeckeWeil.Money.protectCut _ q37 q56
                                                                 (Real.sqrt_nonneg q32) :); have q58 := (HeckeWeil.Money.protectCut _ q23 (HeckeWeil.Money.protectCut _ q29 q57) :); have q61 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                                 (HeckeWeil.Money.payRight 1 q60 q15 q4 q5 q59) (HeckeWeil.Money.payZero 1 (q4 + q60)) q58 :); have q78 := (HeckeWeil.Money.protectCut _ q71
                                                                 (HeckeWeil.Money.protectCut _ q76 q58) q77 :); have q79 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _
                                                                 (HeckeWeil.Money.Bridge.right q2) HeckeWeil.Money.DB.onePos (HeckeWeil.Money.Translate.unitP _ q65 q78) :); have q80 := (HeckeWeil.Money.payLe 100 (q4 + q60) (q4 + q7)
                                                                 (HeckeWeil.Money.scale 100 q3 + q7) (Real.log 1) q3 q63 q64 q79 :); have q81 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q13 q17)
                                                                 (HeckeWeil.Money.stepTL _ _ _ q61 q80) :); (HeckeWeil.Money.crash _ q81 :)
                                                               exact Classical.byContradiction q82))
  change u.P * _ ≤ _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @Cabinet.sound (ActDataV.script d) c.S.toCabinet
   have q3 := @WC.cFull (FinPlace (ActDataV.script d).K) (Script.wt (ActDataV.script d)) c.S.W
   have q4 := @instFThOfFlagTheory (Obj.Cut (P c).obj) qi2
   let q5 := dist x y
   let q6 : ℝ := Nat.cast (Param.r u.base)
   let q7 := Real.log q6
   have q8 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q18 := fun (q9 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q10 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q12 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q9 :); have q13 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30715692 _))) q10 :); have q17 := (fun (q11 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q15 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q14 q11 :); have q16 := (HeckeWeil.Money.stepTT _ _ _ q12 (HeckeWeil.Money.stepTT _ _ _ q13 q15) :);
     (HeckeWeil.Money.crash _ q16 :) :); (HeckeWeil.Money.refuteLt _ _ q17 :)
   have q19 := HeckeWeil.Money.protectCut _ q18 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q20 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q8 2) HeckeWeil.Money.DB.onePos q19
   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q22 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q23 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q22
   have q24 := HeckeWeil.Money.NormLemma.tr _ _ _ q23 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q25 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q24
   let q26 : ℝ := Nat.cast u.base.t
   have q27 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q25) (HeckeWeil.Money.NormLemma.rr q26)
   have q28 := HeckeWeil.Money.Translate.yes _ _ q27 (Param.t_big u.base)
   have q29 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q28
   let q31 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q26)
   let q32 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q26
   have q35 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q31) _ (HeckeWeil.Money.payLeaf 0 1 q32)
   have q36 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q35
   have q37 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q32) _ (HeckeWeil.Money.payLeaf 1 1 q31)
   have q38 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ q37
   have q43 := fun (q30 : q31 = q32) (q33 : q31 ≤ q7) => have q39 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q36 q38 (HeckeWeil.Money.flipEq _ _ q30) :); have q42 := (fun (q34 : q7 < q32) => have q40 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q31 q7 q38 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payLeaf 1 1 q7)) q33) (@HeckeWeil.Money.payLt 0 _ _ _ q7 q32 (@HeckeWeil.Money.payLeft 1 _ _ _ q7
     (@HeckeWeil.Money.payLeaf 1 1 q7)) q36 q34) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q39 q40) :) :); (HeckeWeil.Money.refuteLt _ _ q42 :)
   have q44 := HeckeWeil.Money.NormLemma.ticomm q26 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q45 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q46 := HeckeWeil.Money.DB.rpPos _ q26 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q47 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q26 q26
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q26)))
   have q48 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) q47
   have q49 := HeckeWeil.Money.Translate.yes _ _ q48 (Param.r_eq u.base)
   have q50 := HeckeWeil.Money.DB.logPosLe _ _ q46 (HeckeWeil.Money.flipEq _ _ q49)
   have q51 := HeckeWeil.Money.protectCut _ q43 (HeckeWeil.Money.DB.rpLog _ _ _ q44 q45) q50
   have q52 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q7) (HeckeWeil.Money.DB.mulPP _ _ q20 q29) q51
   let q54 := HeckeWeil.Money.NormLemma.qp 99 0 * q7
   have q58 := fun (q53 : q54 ≤ 0) => have q57 := (fun (q55 : 0 < q7) => have q56 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q7) q55 :); (HeckeWeil.Money.absurdLt _ _ q56 q53 :) :);
     (HeckeWeil.Money.refuteLt _ _ q57 :)
   let q60 := HeckeWeil.Money.scale 1 q54
   let q61 := HeckeWeil.Money.scale 100 q7
   let q65 := q54 ^ HeckeWeil.Money.NormLemma.qp 0 24
   let q67 := q65⁻¹
   let q68 := scale c.q
   let q69 := √q68
   let q70 := q67 * q69
   let q71 := Real.log q70
   let q72 := Real.log q67
   let q73 := Real.log q69
   let q75 := Real.log q5
   let q77 := √(q68 * ParamV.P u)
   let q78 := Real.log q77
   let q79 := Real.log (q68 * ParamV.P u)
   let q83 := Real.log q68
   let q84 := Real.log (ParamV.P u)
   let q88 := q5 ^ 2
   let q89 := q88 * ParamV.P u
   let q90 := Real.log q89
   let q91 := Real.log q88
   let q93 := Real.log q26
   let q101 := q54 ^ HeckeWeil.Money.NormLemma.qp 2 99
   let q102 := q101⁻¹
   let q103 := q102 * q77
   let q104 := q103 ^ 2
   let q108 := Real.log q65
   let q112 := Real.log q104
   let q113 := Real.log q103
   let q115 := Real.log q102
   let q116 := Real.log q101
   have q119 := HeckeWeil.Money.payLeaf 4096000000 4096000000 q116
   let q120 := HeckeWeil.Money.scale 4096000000 q115
   have q121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q119)
   let q122 := HeckeWeil.Money.scale 2048000000 q79
   let q123 := q122 + HeckeWeil.Money.scale 2048000000 q83
   let q124 := HeckeWeil.Money.scale 4096000000 q78
   let q125 := q123 + (q124 + HeckeWeil.Money.scale 4096000000 q113)
   let q126 := HeckeWeil.Money.scale 2048000000 q84
   let q127 := q126 + HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q128 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + q127
   let q129 := Real.log q7
   let q130 := HeckeWeil.Money.scale 40960000 q129
   let q131 := Real.log q54
   let q132 := HeckeWeil.Money.scale 163840000 q131
   let q133 := q130 + q132
   let q134 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000
     (Real.log 1) + q133
   let q135 := q128 + q134
   have q136 := HeckeWeil.Money.payRight _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q121)
   let q137 := HeckeWeil.Money.scale 4096000000 q75
   let q138 := HeckeWeil.Money.scale 2048000000 q91 + q137
   let q139 := HeckeWeil.Money.scale 2048000000 q112 + q138
   let q140 := HeckeWeil.Money.scale 2048000000 q90
   let q141 := HeckeWeil.Money.scale 4096000000 q108
   let q142 := q140 + q141
   let q143 := HeckeWeil.Money.scale 4096000000 q73
   let q144 := HeckeWeil.Money.scale 4096000000 q72 + q143
   let q145 := q142 + q144
   let q146 := q139 + q145
   let q147 := HeckeWeil.Money.scale 4096000000 q71
   let q148 := Real.log q32
   let q149 := HeckeWeil.Money.scale 40960000 q148
   let q150 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q149
   let q151 := q147 + q150
   let q152 := HeckeWeil.Money.scale 40960000 q93
   let q153 := q152 + HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
   let q154 := q151 + q153
   let q155 := q146 + q154
   have q156 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q136)
   have q157 := HeckeWeil.Money.payLeaf 4096000000 4096000000 q115
   let q158 := HeckeWeil.Money.scale 8192000000 q116
   have q159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payRight _ _ _ q158 _ q157)
   have q160 := HeckeWeil.Money.payRight _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q159)
   let q162 := HeckeWeil.Money.scale 8192000000 q115
   let q163 := q158 + q162
   let q164 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q163
   have q165 := HeckeWeil.Money.payRight _ _ _ q164 _ (@HeckeWeil.Money.payRight 4096000000 _ _ q123 q113 (@HeckeWeil.Money.payRight 4096000000 _ _ q124 q113 (@HeckeWeil.Money.payLeaf 0 4096000000 q113)))
   have q166 := HeckeWeil.Money.payLeft _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q135 _ q165)
   let q167 := HeckeWeil.Money.scale 0 q113
   let q168 := q124 + q167
   let q169 := q123 + q168
   let q170 := q164 + q169
   let q171 := q135 + q170
   have q172 := HeckeWeil.Money.payScale 2048000000 2 (q171 + q155) (q135 + (q164 + q125) + q155) q113 q166
   have q173 := HeckeWeil.Money.payLeft _ _ _ q154 _ (@HeckeWeil.Money.payLeft 2048000000 q139 _ q145 q112 (@HeckeWeil.Money.payLeft 2048000000 _ _ q138 q112 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 q112)))
   have q175 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payLeaf 0 2048000000 q91)
   let q176 := HeckeWeil.Money.scale 4096000000 q112
   have q177 := HeckeWeil.Money.payLeft _ _ _ q145 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q175)
   have q178 := HeckeWeil.Money.payRight _ _ _ q171 _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q177)
   have q179 := HeckeWeil.Money.payLeaf 4096000000 4096000000 q75
   let q180 := HeckeWeil.Money.scale 0 q91
   have q181 := HeckeWeil.Money.payRight _ _ _ q176 _ (HeckeWeil.Money.payRight _ _ _ q180 _ q179)
   have q182 := HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payLeft _ _ _ q145 _ q181)
   let q183 := HeckeWeil.Money.scale 8192000000 q75
   let q184 := q176 + (q180 + q183)
   have q185 := HeckeWeil.Money.payScale 2048000000 2 (q171 + (q176 + (q180 + q137) + q145 + q154)) (q171 + (q184 + q145 + q154)) q75 (HeckeWeil.Money.payRight _ _ _ q171 _ q182)
   have q188 := HeckeWeil.Money.payRight _ _ _ q142 _ (@HeckeWeil.Money.payLeft 4096000000 _ _ q143 q72 (@HeckeWeil.Money.payLeaf 0 4096000000 q72))
   have q189 := HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q184 _ q188)
   let q190 := HeckeWeil.Money.scale 0 q72
   let q191 := q190 + q143
   have q192 := HeckeWeil.Money.payLeft _ _ _ q191 _ (@HeckeWeil.Money.payRight 4096000000 _ q141 q140 q108 (@HeckeWeil.Money.payLeaf 0 4096000000 q108))
   have q193 := HeckeWeil.Money.payLeft _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q184 _ q192)
   have q194 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q171 _ q193)
   have q196 := HeckeWeil.Money.payLeft _ _ _ q170 _ (@HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q128 q134 _
     (@HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q127 _
     (@HeckeWeil.Money.payLeaf 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q197 := HeckeWeil.Money.scale 0 q108
   let q198 := q184 + (q140 + q197 + q191)
   let q199 := q198 + q154
   let q200 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + q127
   let q201 := q200 + q134 + q170
   let q202 := q201 + q199
   have q203 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q202 (q171 + q199) 1 (HeckeWeil.Money.payLeft _ _ _ q199 _ q196)
   have q204 := HeckeWeil.Money.payLeaf 40960000 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1) _ (HeckeWeil.Money.payRight _ _ _ q126 _ q204)
   have q206 := HeckeWeil.Money.payLeft _ _ _ q170 _ (HeckeWeil.Money.payLeft _ _ _ q134 _ q205)
   have q207 := HeckeWeil.Money.payScale 40960000 1 q202 (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (q126 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q134 + q170 + q199)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q199 _ q206)
   have q209 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q210 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _
     (HeckeWeil.Money.payRight _ _ _ q152 _ q209)
   have q211 := HeckeWeil.Money.payRight _ _ _ q198 _ (HeckeWeil.Money.payRight _ _ _ q151 _ q210)
   have q214 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log 1)
   have q215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q214
   have q216 := HeckeWeil.Money.payRight _ _ _ q200 _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q215)
   let q217 := q152 + HeckeWeil.Money.scale 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q218 := HeckeWeil.Money.payLeft _ _ _ (q198 + (q151 + (q217 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _
     (HeckeWeil.Money.payLeft _ _ _ q170 _ q216)
   have q220 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q221 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q220
   have q222 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q221)
   let q223 := q200 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 163840000
     (Real.log 1) + q133)
   let q224 := q223 + q170
   have q225 := HeckeWeil.Money.payRight _ _ _ q224 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q222)
   let q226 := q198 + (q151 + (q217 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q227 := HeckeWeil.Money.payScale 40960000 1 (q224 + q226) (q224 + (q198 + (q151 + (q217 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q225
   have q228 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q228
   have q230 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q229)
   have q231 := HeckeWeil.Money.payRight _ _ _ q224 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q230)
   have q232 := HeckeWeil.Money.payRight _ _ _ q223 _ (@HeckeWeil.Money.payLeft 40960000 q164 _ q169 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q163 _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
   have q234 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q235 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q234
   have q236 := HeckeWeil.Money.payRight _ _ _ q200 _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q235)
   let q237 := HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q163
   let q238 := q237 + q169
   have q239 := HeckeWeil.Money.payLeft _ _ _ q226 _ (HeckeWeil.Money.payLeft _ _ _ q238 _ q236)
   let q240 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000
     (Real.log 1) + q133
   let q241 := q200 + q240
   let q242 := q241 + q238
   have q243 := HeckeWeil.Money.payScale 40960000 2 (q242 + q226) (q200 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1) + q133) + q238 + q226) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q239
   have q244 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
   have q245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q244
   have q246 := HeckeWeil.Money.payRight _ _ _ q200 _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q245)
   have q247 := HeckeWeil.Money.payLeft _ _ _ q226 _ (HeckeWeil.Money.payLeft _ _ _ q238 _ q246)
   have q248 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q228
   have q249 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payRight _ _ _ q217 _ q248)
   have q250 := HeckeWeil.Money.payRight _ _ _ q242 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q249)
   have q253 := HeckeWeil.Money.payRight _ _ _ q184 _ (@HeckeWeil.Money.payLeft 2048000000 _ _ q191 q90 (@HeckeWeil.Money.payLeft 2048000000 _ q140 q197 q90 (@HeckeWeil.Money.payLeaf 0 2048000000 q90)))
   let q254 := q217 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
   let q255 := q151 + q254
   have q256 := HeckeWeil.Money.payRight _ _ _ q242 _ (HeckeWeil.Money.payLeft _ _ _ q255 _ q253)
   have q257 := HeckeWeil.Money.payLeft _ _ _ q183 _ (HeckeWeil.Money.payLeaf 0 2048000000 q91)
   let q258 := HeckeWeil.Money.scale 0 q90
   let q259 := q258 + q197
   let q260 := q259 + q191
   have q261 := HeckeWeil.Money.payLeft _ _ _ q260 _ (HeckeWeil.Money.payRight _ _ _ q176 _ q257)
   have q262 := HeckeWeil.Money.payRight _ _ _ q242 _ (HeckeWeil.Money.payLeft _ _ _ q255 _ q261)
   have q263 := HeckeWeil.Money.payLeaf 2048000000 2048000000 q84
   have q264 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q263
   have q265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1) _ q264
   have q266 := HeckeWeil.Money.payLeft _ _ _ q238 _ (HeckeWeil.Money.payLeft _ _ _ q240 _ q265)
   let q267 := q176 + (HeckeWeil.Money.scale 2048000000 q91 + q183)
   let q268 := q267 + q260 + q255
   have q269 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q262 (HeckeWeil.Money.payLeft _ _ _ q268 _ q266)
   have q271 := HeckeWeil.Money.payRight _ _ _ q267 _ (@HeckeWeil.Money.payRight 4096000000 _ q191 q259 q73 (@HeckeWeil.Money.payRight 4096000000 _ q143 q190 q73 (@HeckeWeil.Money.payLeaf 0 4096000000 q73)))
   let q272 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + (HeckeWeil.Money.scale 4096000000 q84 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q240
   let q273 := q272 + q238
   have q274 := HeckeWeil.Money.payRight _ _ _ q273 _ (HeckeWeil.Money.payLeft _ _ _ q255 _ q271)
   let q275 := q267 + (q259 + (q190 + HeckeWeil.Money.scale 0 q73))
   let q276 := q275 + q255
   have q277 := HeckeWeil.Money.payScale 2048000000 2 (q273 + q276) (q273 + q268) q73 q274
   have q278 := HeckeWeil.Money.payLeaf 2048000000 2048000000 q83
   have q279 := HeckeWeil.Money.payLeft _ _ _ q168 _ (HeckeWeil.Money.payRight _ _ _ q122 _ q278)
   have q280 := HeckeWeil.Money.payRight _ _ _ q272 _ (HeckeWeil.Money.payRight _ _ _ q237 _ q279)
   have q282 := HeckeWeil.Money.payLeaf 2048000000 2048000000 q79
   have q283 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2048000000 q83) _ q282
   have q284 := HeckeWeil.Money.payRight _ _ _ q237 _ (HeckeWeil.Money.payLeft _ _ _ q168 _ q283)
   have q285 := HeckeWeil.Money.payLeft _ _ _ q276 _ (HeckeWeil.Money.payRight _ _ _ q241 _ q284)
   have q287 := HeckeWeil.Money.payRight _ _ _ q237 _ (@HeckeWeil.Money.payRight 4096000000 q168 _ q123 q78 (@HeckeWeil.Money.payLeft 4096000000 q124 _ q167 q78 (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q78)))
   have q288 := HeckeWeil.Money.payLeft _ _ _ q276 _ (HeckeWeil.Money.payRight _ _ _ q241 _ q287)
   let q289 := q123 + (HeckeWeil.Money.scale 8192000000 q78 + q167)
   let q290 := q241 + (q237 + q289)
   have q291 := HeckeWeil.Money.payScale 2048000000 2 (q242 + q276) (q290 + q276) q78 q288
   have q295 := HeckeWeil.Money.payRight _ _ _ q275 _ (@HeckeWeil.Money.payLeft 4096000000 _ q151 q254 q71 (@HeckeWeil.Money.payLeft 4096000000 _ q147 q150 q71 (@HeckeWeil.Money.payLeaf 0 4096000000 q71)))
   have q296 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q73) _ (HeckeWeil.Money.payLeaf 0 4096000000 q72)
   have q297 := HeckeWeil.Money.payRight _ _ _ q267 _ (HeckeWeil.Money.payRight _ _ _ q259 _ q296)
   let q298 := HeckeWeil.Money.scale 0 q71
   let q299 := q298 + q150
   let q300 := q299 + q254
   have q301 := HeckeWeil.Money.payRight _ _ _ q290 _ (HeckeWeil.Money.payLeft _ _ _ q300 _ q297)
   have q302 := HeckeWeil.Money.payRight _ _ _ q267 _ (@HeckeWeil.Money.payRight 4096000000 _ q144 q259 q73 (@HeckeWeil.Money.payRight 4096000000 _ q143 _ q73 (@HeckeWeil.Money.payLeaf 0 4096000000 q73)))
   have q303 := HeckeWeil.Money.payRight _ _ _ q290 _ (HeckeWeil.Money.payLeft _ _ _ q300 _ q302)
   have q305 := HeckeWeil.Money.payRight _ _ _ q241 _ (@HeckeWeil.Money.payLeft 4096000000 _ q237 q289 q116 (@HeckeWeil.Money.payRight 4096000000 _ q163 _ q116 (@HeckeWeil.Money.payLeft 4096000000 _ q158 q162 q116 q119)))
   let q306 := q267 + (q259 + q144) + q300
   let q307 := HeckeWeil.Money.scale 4096000000 q116
   let q308 := q307 + q162
   let q309 := HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q308 + q289
   let q310 := q241 + q309 + q306
   have q311 := HeckeWeil.Money.payScale 40960000 100 q310 (q290 + q306) q116 (HeckeWeil.Money.payLeft _ _ _ q306 _ q305)
   have q312 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 122880000 q132 _ q130 q131 (@HeckeWeil.Money.payLeaf 163840000 122880000 q131))
   have q313 := HeckeWeil.Money.payLeft _ _ _ q309 _ (HeckeWeil.Money.payRight _ _ _ q200 _ q312)
   let q314 := q200 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000
     (Real.log 1) + (q130 + HeckeWeil.Money.scale 286720000 q131)) + q309 + q306
   have q315 := HeckeWeil.Money.payScale 40960000 3 q310 q314 q131 (HeckeWeil.Money.payLeft _ _ _ q306 _ q313)
   have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) _ (@HeckeWeil.Money.payRight 163840000 _ _ q130 q131 (@HeckeWeil.Money.payLeaf 122880000 163840000 q131))
   have q318 := HeckeWeil.Money.payLeft _ _ _ q309 _ (HeckeWeil.Money.payRight _ _ _ q200 _ q317)
   let q319 := HeckeWeil.Money.scale 122880000 q131
   let q320 := q200 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000
     (Real.log 1) + (q130 + q319)) + q309
   let q321 := q320 + q306
   have q322 := HeckeWeil.Money.payScale 163840000 1 q321 q314 q131 (HeckeWeil.Money.payLeft _ _ _ q306 _ q318)
   have q323 := HeckeWeil.Money.payRight _ _ _ q267 _ (@HeckeWeil.Money.payLeft 4096000000 q259 _ q144 q108 (@HeckeWeil.Money.payRight 4096000000 q197 q141 q258 q108 (@HeckeWeil.Money.payLeaf 0 4096000000 q108)))
   have q324 := HeckeWeil.Money.payRight _ _ _ q320 _ (HeckeWeil.Money.payLeft _ _ _ q300 _ q323)
   let q325 := q258 + q141 + q144
   let q326 := q267 + q325
   let q327 := q326 + q300
   have q328 := HeckeWeil.Money.payScale 163840000 25 q321 (q320 + q327) q108 q324
   have q331 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q332 := HeckeWeil.Money.payLeft _ _ _ q289 _ (HeckeWeil.Money.payLeft _ _ _ q308 _ q331)
   let q333 := HeckeWeil.Money.scale 0 q129
   have q334 := HeckeWeil.Money.payRight _ _ _ (q200 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1) + (q333 + q319))) _ q332
   have q335 := HeckeWeil.Money.payLeft _ _ _ q319 _ (HeckeWeil.Money.payLeaf 0 40960000 q129)
   have q336 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q335
   have q337 := HeckeWeil.Money.payLeft _ _ _ q309 _ (HeckeWeil.Money.payRight _ _ _ q200 _ q336)
   have q338 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q327 _ q334) (HeckeWeil.Money.payLeft _ _ _ q327 _ q337)
   have q339 := HeckeWeil.Money.payRight _ _ _ q333 _ (HeckeWeil.Money.payLeaf 122880000 40960000 q131)
   let q340 := q333 + q132
   have q341 := HeckeWeil.Money.payRight 40960000 (q333 + q319) q340 (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) q131 q339
   let q342 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q308
   have q343 := HeckeWeil.Money.payLeft _ _ _ (q342 + q289) _ (HeckeWeil.Money.payRight _ _ _ q200 _ q341)
   have q350 := fun (q344 : 0 < q65) (q345 : 0 < HeckeWeil.Money.NormLemma.qp 0 24) (q346 : 0 ≤ q54) => have q349 := (fun (q347 : q54 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.rpZeroPos _ _ q345 q346 q347) q344 :);
     (HeckeWeil.Money.refuteLe _ _ q349 :)
   let q353 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000
     (Real.log 1) + q340
   let q354 := q200 + q353
   have q355 := HeckeWeil.Money.payRight _ _ _ q354 _ (@HeckeWeil.Money.payLeft 4096000000 _ q342 q169 q115 (@HeckeWeil.Money.payRight 4096000000 _ q308 _ q115 (@HeckeWeil.Money.payRight 4096000000 q120 q162 q307 q115 q157)))
   have q356 := HeckeWeil.Money.payRight _ _ _ q342 _ (@HeckeWeil.Money.payRight 4096000000 q168 _ q123 q78 (@HeckeWeil.Money.payLeft 4096000000 q124 _ q167 q78 (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q78)))
   have q357 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payRight _ _ _ q354 _ q356)
   have q358 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q327 _ q355) q357
   let q359 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + (q307 + q120)
   have q360 := HeckeWeil.Money.payRight _ _ _ q359 _ (@HeckeWeil.Money.payRight 4096000000 q168 _ q123 q113 (@HeckeWeil.Money.payRight 4096000000 q167 _ q124 q113 (@HeckeWeil.Money.payLeaf 0 4096000000 q113)))
   have q361 := HeckeWeil.Money.payLeft _ _ _ q327 _ (HeckeWeil.Money.payRight _ _ _ q354 _ q360)
   let q366 := HeckeWeil.Money.scale 0 q93 + HeckeWeil.Money.scale 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q367 := q366 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
   have q368 := HeckeWeil.Money.payLeft _ _ _ q367 _ (@HeckeWeil.Money.payRight 40960000 _ q150 q298 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q149 _ (@HeckeWeil.Money.payLeaf 0 40960000 _)))
   let q369 := q359 + q125
   let q370 := q354 + q369
   have q371 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payRight _ _ _ q326 _ q368)
   have q372 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
     (HeckeWeil.Money.payLeaf 0 40960000 q93)
   have q373 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q372
   have q374 := HeckeWeil.Money.payRight _ _ _ q326 _ (HeckeWeil.Money.payRight _ _ _ q299 _ q373)
   have q375 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q371 (HeckeWeil.Money.payRight _ _ _ q370 _ q374)
   have q376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q148)
   have q377 := HeckeWeil.Money.payLeft _ _ _ q367 _ (HeckeWeil.Money.payRight _ _ _ q298 _ q376)
   have q378 := HeckeWeil.Money.payRight _ _ _ q370 _ (HeckeWeil.Money.payRight _ _ _ q326 _ q377)
   have q381 := HeckeWeil.Money.payLeft _ _ _ q369 _ (@HeckeWeil.Money.payLeft 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 _ q200 q353 _
     (@HeckeWeil.Money.payLeft 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 _ _ q127 _
     (@HeckeWeil.Money.payLeaf 0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 _)))
   let q382 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 81920000 q148
   let q383 := q298 + q382
   let q384 := q326 + (q383 + q367)
   let q385 := HeckeWeil.Money.scale 0 1 + q127
   let q386 := q385 + q353 + q369 + q384
   have q387 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 6931 q386 (q370 + q384) 1 (HeckeWeil.Money.payLeft _ _ _ q384 _ q381)
   have q388 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q389 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q388
   have q390 := HeckeWeil.Money.payRight _ _ _ q385 _ (HeckeWeil.Money.payLeft _ _ _ q340 _ q389)
   have q391 := HeckeWeil.Money.payLeft _ _ _ q384 _ (HeckeWeil.Money.payLeft _ _ _ q369 _ q390)
   let q392 := q385 + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637071440000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000
     (Real.log 1) + q340) + q369 + q384
   have q393 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 10000 q386 q392 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q391
   have q396 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318345510000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q397 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q396
   have q398 := HeckeWeil.Money.payRight _ _ _ q385 _ (HeckeWeil.Money.payLeft _ _ _ q340 _ q397)
   have q399 := HeckeWeil.Money.payLeft _ _ _ q384 _ (HeckeWeil.Money.payLeft _ _ _ q369 _ q398)
   let q400 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000
     (Real.log 1) + q340
   let q401 := q385 + q400 + q369 + q384
   have q402 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 10000 q401 q392 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q399
   have q403 := HeckeWeil.Money.payLeaf 0 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
   have q404 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q403)
   have q405 := HeckeWeil.Money.payLeft _ _ _ q384 _ (HeckeWeil.Money.payLeft _ _ _ q369 _ q404)
   let q406 := q128 + q400 + q369 + q384
   have q407 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 6932 q401 q406 1 q405
   have q408 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 190210000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q409 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q408
   have q410 := HeckeWeil.Money.payRight _ _ _ q128 _ (HeckeWeil.Money.payLeft _ _ _ q340 _ q409)
   have q411 := HeckeWeil.Money.payLeft _ _ _ q384 _ (HeckeWeil.Money.payLeft _ _ _ q369 _ q410)
   let q412 := q128 + q353 + q369
   let q413 := q412 + q384
   have q414 := HeckeWeil.Money.payScale 10000 19021 q413 q406 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q411
   have q415 := HeckeWeil.Money.payRight _ _ _ q326 _ (@HeckeWeil.Money.payRight 40960000 q367 _ q383 _ (@HeckeWeil.Money.payRight 40960000 _ _ q366 _ (@HeckeWeil.Money.payLeft 40960000 _ _ _ _ q220)))
   have q416 := HeckeWeil.Money.payScale 10000 4096 q413 (q412 + (q326 + (q383 + (q366 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q412 _ q415)
   have q417 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q93) _ q209
   have q418 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q417
   have q419 := HeckeWeil.Money.payRight _ _ _ q326 _ (HeckeWeil.Money.payRight _ _ _ q383 _ q418)
   have q420 := HeckeWeil.Money.payRight _ _ _ q326 _ (@HeckeWeil.Money.payRight 40960000 _ q153 q383 q93 (@HeckeWeil.Money.payLeft 40960000 _ _ _ q93 (@HeckeWeil.Money.payLeft 40960000 _ q152 _ q93
     (HeckeWeil.Money.payLeaf 0 40960000 q93))))
   have q424 := HeckeWeil.Money.payLeft _ _ _ (q383 + q153) _ (@HeckeWeil.Money.payLeft 4096000000 _ q267 q325 q75 (@HeckeWeil.Money.payRight 4096000000 q138 _ q176 q75 (@HeckeWeil.Money.payRight 4096000000 q137 q183 _ q75 q179)))
   have q425 := HeckeWeil.Money.payRight _ _ _ (q176 + q138 + q325) _ (@HeckeWeil.Money.payLeft 4096000000 q383 _ q153 q71 (@HeckeWeil.Money.payLeft 4096000000 q298 q147 q382 q71 (@HeckeWeil.Money.payLeaf 0 4096000000 q71)))
   let q427 := q147 + q382 + q153
   have q428 := HeckeWeil.Money.payLeft _ _ _ q427 _ (@HeckeWeil.Money.payLeft 2048000000 q139 _ q325 q112 (@HeckeWeil.Money.payLeft 2048000000 _ q176 q138 q112 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 q112)))
   have q429 := HeckeWeil.Money.payRight _ _ _ q139 _ (@HeckeWeil.Money.payLeft 2048000000 _ q142 q144 q90 (@HeckeWeil.Money.payLeft 2048000000 q258 q140 q141 q90 (@HeckeWeil.Money.payLeaf 0 2048000000 q90)))
   have q430 := HeckeWeil.Money.payRight _ _ _ q412 _ (HeckeWeil.Money.payLeft _ _ _ q427 _ q429)
   have q433 := HeckeWeil.Money.payRight _ _ _ q412 _ (@HeckeWeil.Money.payRight 40960000 _ q427 q146 q148 (@HeckeWeil.Money.payLeft 40960000 _ _ q153 q148 (@HeckeWeil.Money.payRight 40960000 _ q382 q147 q148 q376)))
   have q434 := HeckeWeil.Money.payLeft _ _ _ q132 _ (HeckeWeil.Money.payLeaf 0 40960000 q129)
   have q435 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 122880000 (Real.log 1)) _ q434
   have q436 := HeckeWeil.Money.payLeft _ _ _ q369 _ (HeckeWeil.Money.payRight _ _ _ q128 _ q435)
   let q437 := q146 + (q147 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q149) + q153)
   have q439 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
   have q440 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q439
   have q441 := HeckeWeil.Money.payRight _ _ _ q128 _ (HeckeWeil.Money.payLeft _ _ _ q133 _ q440)
   have q442 := HeckeWeil.Money.payLeft _ _ _ q437 _ (HeckeWeil.Money.payLeft _ _ _ q369 _ q441)
   have q443 := HeckeWeil.Money.payLeft _ _ _ q369 _ (@HeckeWeil.Money.payRight 81920000 _ q134 q128 _ (@HeckeWeil.Money.payLeft 81920000 _ _ q133 _ (@HeckeWeil.Money.payLeft 81920000 _ _ _ _ q234)))
   let q444 := q135 + q369
   have q445 := HeckeWeil.Money.payScale 40960000 2 (q128 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 81920000 (Real.log 1) + q133) + q369 + q437) (q444 + q437) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q437 _ q443)
   have q446 := HeckeWeil.Money.payLeft _ _ _ q153 _ (@HeckeWeil.Money.payRight 40960000 _ q150 q147 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q149 _ (@HeckeWeil.Money.payLeaf 0 40960000 _)))
   have q447 := HeckeWeil.Money.payRight _ _ _ q444 _ (HeckeWeil.Money.payRight _ _ _ q146 _ q446)
   have q453 := fun (q59 : q60 = q61 → q31 = q32 → 0 < q54 → q7 ≤ q31 → 0 < q32) (q62 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q63 : q32 ≤ q7) (q64 : 0 < q65) (q66 : q71 = q72 + q73) (q74 : q75 ≤ q71) (q76 : HeckeWeil.Money.scale 2 q78 = q79) (q80 : q7 ≤ q31) (q81 : 0 < q77) (q82 : q79 = q83 + q84) (q85 : HeckeWeil.Money.scale 2 q73 = q83) (q86 : q31 = q32)
     (q87 : q90 = q91 + q84) (q92 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q93) (q94 : HeckeWeil.Money.scale 19021
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q95 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q96 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q97 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q98 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q99 : Real.log 1 = 0) (q100 : q104 < q89) (q105 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q106 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q107 : q72 = -q108) (q109 : 0 < HeckeWeil.Money.NormLemma.qp 0 24) (q110 : q91 = HeckeWeil.Money.scale 2 q75) (q111 : q112 = HeckeWeil.Money.scale 2 q113) (q114 : q115 = -q116) (q117 : q60 = q61) =>
     have q161 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q156 (HeckeWeil.Money.payLeft _ _ _ q155 _ q160) (@HeckeWeil.Money.flipEq q115 _ q114) :); have q174 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q172
     (HeckeWeil.Money.payRight _ _ _ q171 _ q173) (@HeckeWeil.Money.flipEq q112 _ q111) :); have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q178 q185 (HeckeWeil.Money.weakenEq _ _ q110) :); have q187 := (HeckeWeil.Money.stepLL _ _ _ q161
     (HeckeWeil.Money.stepLL _ _ _ q174 q186) :); have q195 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q171 _ q189) q194 (@HeckeWeil.Money.weakenEq q72 _ q107) :);
     have q208 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q203 q207 (@HeckeWeil.Money.flipEq _ _ q106) :); have q212 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q199 _ q206) (HeckeWeil.Money.payRight _ _ _ q201 _ q211)
     (@HeckeWeil.Money.flipEq _ _ q105) :); have q213 := (HeckeWeil.Money.stepLL _ _ _ q195 (HeckeWeil.Money.stepLL _ _ _ q208 q212) :); have q219 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 81920000 _) q218
     (HeckeWeil.Money.flipEq _ _ q99) :); have q233 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q227 q231) (HeckeWeil.Money.payLeft _ _ _ q226 _ q232) (@HeckeWeil.Money.flipEq _ _ q96) :);
     have q251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q243 q247) q250 (@HeckeWeil.Money.flipEq _ _ q95) :); have q252 := (HeckeWeil.Money.stepLL _ _ _ q219 (HeckeWeil.Money.stepLL _ _ _ q233 q251) :);
     have q270 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q256 q269 (@HeckeWeil.Money.weakenEq q90 _ q87) :); have q281 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q277 (HeckeWeil.Money.payLeft _ _ _ q276 _ q280)
     (@HeckeWeil.Money.weakenEq _ q83 q85) :); have q286 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 2048000000 _ _ _ q83 q84 (@HeckeWeil.Money.payLeft 2048000000 q242 _ q276 q83
     (@HeckeWeil.Money.payRight 2048000000 q238 _ q241 q83 (HeckeWeil.Money.payRight _ _ _ q237 _ q279))) (@HeckeWeil.Money.payLeft 2048000000 _ _ q276 q84 (@HeckeWeil.Money.payLeft 2048000000 q241 q272 _ q84
     (HeckeWeil.Money.payLeft _ _ _ q240 _ q265)))) q285 (@HeckeWeil.Money.flipEq q79 _ q82) :); have q292 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q285 q291 (@HeckeWeil.Money.flipEq _ q79 q76) :); have q293 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q270 q281) (HeckeWeil.Money.stepLL _ _ _ q286 q292) :); have q294 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q187 q213) (HeckeWeil.Money.stepLL _ _ _ q252 q293) :);
     have q304 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q290 _ q295) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q301 q303) (@HeckeWeil.Money.weakenEq q71 _ q66) :); have q421 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q412 _ q419) (HeckeWeil.Money.payRight _ _ _ q412 _ q420) q92 :); have q422 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q414 q416 q94) q421 :);
     have q423 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q402 q407 q97) q422 :); have q426 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q412 _ q424)
     (HeckeWeil.Money.payRight _ _ _ q412 _ q425) q74 :); have q448 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q442 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q445 q447) q62 :); have q452 := (fun (q118 : 0 ≤ q54) =>
     have q316 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q311 q315 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q54 2 99 q118)) :); have q329 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q322 q328 (@HeckeWeil.Money.flipEq _ _
     (@HeckeWeil.Money.DB.rpQ q54 0 24 q118)) :); have q330 := (HeckeWeil.Money.stepLL _ _ _ q304 (HeckeWeil.Money.stepLL _ _ _ q316 q329) :); have q351 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.protectCut _ q350 q64 q109 q118) :); have q352 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q338 (HeckeWeil.Money.payLeft _ _ _ q327 _ q343) (HeckeWeil.Money.flipEq _ _ q351) :); have q362 := (HeckeWeil.Money.DB.rpPos _
     (HeckeWeil.Money.NormLemma.qp 2 99) (HeckeWeil.Money.protectCut _ q350 q64 q109 q118) :); have q363 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q101) q362 :); have q364 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.DB.mulPP _ _ q363 q81) :); have q365 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q358 q361 (HeckeWeil.Money.flipEq _ _ q364) :); have q379 := (q59 q117 q86 (HeckeWeil.Money.protectCut _ q350 q64 q109 q118) q80 :);
     have q380 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q379) :); have q394 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q375 q378 q380) (HeckeWeil.Money.payLt _ _ _ _ _ _ q387 q393 q98) :);
     have q395 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q352 q365) q394 :); have q431 := (HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.DB.mulPP _ _ q363 q81) :); have q432 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q412 _ q428) q430 (HeckeWeil.Money.DB.logPosLt _ _ q431 q100) :); have q438 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q433 (HeckeWeil.Money.payLeft _ _ _ q437 _ q436)
     (@HeckeWeil.Money.Bridge.cmpLe _ q32 q148 (@HeckeWeil.Money.Bridge.right q32) _ q7 q129 (HeckeWeil.Money.Bridge.right q7) q379 q63) :); have q449 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q426 q432)
     (HeckeWeil.Money.stepLL _ _ _ q438 q448) :); have q450 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q330 q395) (HeckeWeil.Money.stepTT _ _ _ q423 q449) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q294 q450) :) :); (HeckeWeil.Money.refuteLe _ _ q452 :)
   let q459 := HeckeWeil.Money.scale 0 q54
   let q460 := HeckeWeil.Money.scale 100 q32
   let q461 := q460 + HeckeWeil.Money.scale 100 q31
   let q462 := q61 + q459 + q461
   have q463 := HeckeWeil.Money.payScale 1 1 q462 (q61 + q60 + q461) q54 (@HeckeWeil.Money.payLeft 1 _ _ _ q54 (@HeckeWeil.Money.payRight 1 _ q60 q61 q54 (@HeckeWeil.Money.payLeaf 0 1 q54)))
   let q464 := HeckeWeil.Money.scale 200 q7 + q459
   have q465 := HeckeWeil.Money.payScale 1 100 q462 (q464 + q461) q7 (@HeckeWeil.Money.payLeft 100 _ _ q461 q7 (@HeckeWeil.Money.payLeft 100 q61 _ q459 q7 (@HeckeWeil.Money.payLeaf 100 100 q7)))
   have q467 := HeckeWeil.Money.payRight _ _ _ q460 _ (HeckeWeil.Money.payLeaf 0 100 q31)
   let q468 := HeckeWeil.Money.scale 0 q31
   have q469 := HeckeWeil.Money.payLeft _ _ _ q468 _ (HeckeWeil.Money.payLeaf 100 100 q32)
   let q471 := HeckeWeil.Money.scale 200 q32 + q468
   have q472 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q7) _ (HeckeWeil.Money.payLeaf 0 1 q54)
   have q478 := fun (q454 : q60 = q61) (q455 : q31 = q32) (q456 : 0 < q54) (q457 : q7 ≤ q31) => have q466 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q463 q465 (HeckeWeil.Money.weakenEq _ _ q454) :);
     have q470 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q464 _ q467) (HeckeWeil.Money.payRight _ _ _ q464 _ q469) (HeckeWeil.Money.weakenEq _ _ q455) :); have q473 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payZero 1 (q464 + q471)) (HeckeWeil.Money.payLeft _ _ _ q471 _ q472) q456 :); have q474 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q7 (@HeckeWeil.Money.payLeft 100 q61 _ q60 q7
     (@HeckeWeil.Money.payLeaf 100 100 q7))) (@HeckeWeil.Money.payRight 100 _ q461 _ q31 q467) q457 :); have q477 := (fun (q458 : q32 ≤ 0) => have q475 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q32 _
     (@HeckeWeil.Money.payRight 100 _ q471 _ q32 q469) (@HeckeWeil.Money.payZero 100 _) q458) q474 :); have q476 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q466 q470) (HeckeWeil.Money.stepTL _ _ _ q473 q475) :);
     (HeckeWeil.Money.crash _ q476 :) :); (HeckeWeil.Money.refuteLe _ _ q477 :)
   have q483 := fun (q479 : 0 < q67) => have q482 := (fun (q480 : q65 ≤ 0) => have q481 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q65) q480 :); (HeckeWeil.Money.absurdLe _ _ q481 q479 :) :);
     (HeckeWeil.Money.refuteLe _ _ q482 :)
   have q489 := fun (q484 : 0 < q70) (q485 : 0 ≤ q69) => have q488 := (fun (q486 : q67 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q486 q485) q484 :); (HeckeWeil.Money.refuteLe _ _ q488 :)
   have q495 := fun (q490 : 0 < q88) (q491 : 0 ≤ q5) => have q494 := (fun (q492 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q491 q492) q490 :); (HeckeWeil.Money.refuteLe _ _ q494 :)
   have q501 := fun (q496 : 0 < q89) (q497 : 0 ≤ ParamV.P u) => have q500 := (fun (q498 : q88 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q498 q497) q496 :); (HeckeWeil.Money.refuteLe _ _ q500 :)
   have q502 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q503 := HeckeWeil.Money.NormLemma.tr _ _ _ q502 (HeckeWeil.Money.NormLemma.rpnat q5 1)
   have q504 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q5 2) q503
   have q505 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) q504
   have q506 := HeckeWeil.Money.NormLemma.ticomm (ParamV.P u) q88
   have q507 := (by norm_num : (@Eq ℝ (Nat.cast 3 / 10 ^ 2) (Nat.cast 3 * (10 ^ 2)⁻¹) :))
   have q508 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q509 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
   have q510 := HeckeWeil.Money.NormLemma.tr _ _ _ q509 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
   have q511 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q508 q510)
   have q512 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q511) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
   have q513 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) q512
   have q514 := HeckeWeil.Money.NormLemma.qp_mul 2 0 0 99 2 99 rfl
   have q515 := HeckeWeil.Money.NormLemma.tr _ _ _ q507 (HeckeWeil.Money.NormLemma.tr _ _ _ q513 q514)
   have q516 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 3 2) q515
   have q517 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q54 (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (@HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q7 _)) q516
   have q518 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q77) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q517)
   have q519 := HeckeWeil.Money.NormLemma.tr _ _ _ q518 (HeckeWeil.Money.NormLemma.ticomm q77 q102)
   have q520 := HeckeWeil.Money.Translate.rdiv q77 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)
   have q521 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q77 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q7 * 100) 0.03))) _ q520 q519
   have q522 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q521 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q523 := HeckeWeil.Money.NormLemma.tr _ _ _ q522 (HeckeWeil.Money.NormLemma.rpnat q103 1)
   have q524 := HeckeWeil.Money.NormLemma.tr _ (@HPow.hPow ℝ ℝ ℝ _ (@HDiv.hDiv ℝ ℝ ℝ _ q77 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.03)) (Nat.cast 2)) _ (HeckeWeil.Money.Translate.rpowN (mist c) 2) q523
   have q525 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q505 q506) q524
   have q528 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q6 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ _
     (HeckeWeil.Money.NormLemma.rr q6) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q6 99))
   have q529 := HeckeWeil.Money.Translate.r_le _ _ _ _ q528 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q530 := HeckeWeil.Money.Translate.yes _ _ q529 (@And.left _ _ (@P_bounds u))
   have q531 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q6 50) q530
   have q533 := (by norm_num : (@Eq ℝ (Nat.cast 4 / 10 ^ 2) (Nat.cast 4 * (10 ^ 2)⁻¹) :))
   have q534 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q512
   have q535 := HeckeWeil.Money.NormLemma.qp_mul 3 0 0 99 0 24 rfl
   have q536 := HeckeWeil.Money.NormLemma.tr _ _ _ q533 (HeckeWeil.Money.NormLemma.tr _ _ _ q534 q535)
   have q537 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 4 2) q536
   have q538 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q54 (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (@HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q7 _)) q537
   have q539 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q69) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q538)
   have q540 := HeckeWeil.Money.NormLemma.tr _ _ _ q539 (HeckeWeil.Money.NormLemma.ticomm q69 q67)
   have q541 := HeckeWeil.Money.Translate.rdiv q69 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.04)
   have q542 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q69 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q7 * 100) 0.04))) _ q541 q540
   have q543 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q542
   have q547 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.relax _ _ (scale_pos c.q)) q531
   have q548 := HeckeWeil.Money.stepTL _ _ _ q46 (HeckeWeil.Money.flipEq _ _ q49)
   have q549 := HeckeWeil.Money.DB.logPosLe _ _ q548 (HeckeWeil.Money.weakenEq _ _ q49)
   have q555 := fun (q550 : 0 < q89) (q551 : 0 ≤ q88) => have q554 := (fun (q552 : ParamV.P u ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q551 q552) q550 :); (HeckeWeil.Money.refuteLe _ _ q554 :)
   have q558 := HeckeWeil.Money.DB.sqrtLog _ (HeckeWeil.Money.relax _ _ (scale_pos c.q))
   have q559 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q560 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q563 := fun (q1 : (¬ParamV.P u * q5 ^ 2 ≤ mist c ^ 2 :)) => have q526 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q525 q1) :); have q527 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.DB.evenNN q103 1) q526 :); have q532 := (HeckeWeil.Money.protectCut _ q495 (HeckeWeil.Money.protectCut _ q501 q527 q531) (@dist_nonneg _ _ x y) :); have q544 := (HeckeWeil.Money.stepTL _ _ _ q532
     (HeckeWeil.Money.Translate.yes _ _ q543 h) :); have q545 := (HeckeWeil.Money.protectCut _ q489 q544 (Real.sqrt_nonneg q68) :); have q546 := (HeckeWeil.Money.DB.logPosLe _ _ q532 (HeckeWeil.Money.Translate.yes _ _ q543 h) :);
     have q556 := (HeckeWeil.Money.protectCut _ q555 q527 (HeckeWeil.Money.DB.evenNN q5 1) :); have q557 := (HeckeWeil.Money.DB.mulPP _ _ (scale_pos c.q) q556 :); have q561 := (HeckeWeil.Money.protectCut _ q453
     (HeckeWeil.Money.protectCut _ q478) (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q8 2) HeckeWeil.Money.DB.onePos q19) q51 (HeckeWeil.Money.protectCut _ q483 q545)
     (HeckeWeil.Money.DB.mulLogP _ _ q544) q546 (HeckeWeil.Money.DB.sqrtLog _ q547) q549 (HeckeWeil.Money.DB.sqrtP _ q557) (HeckeWeil.Money.DB.mulLogP _ _ q557) q558 (HeckeWeil.Money.DB.rpLog _ _ _ q44 q45)
     (HeckeWeil.Money.DB.mulLogP _ _ q527) (@HeckeWeil.Money.DB.logPosLe _ q26 (@Real.exp_pos _) q28) q559 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
     (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q526 (@Real.log_exp _) q560 (Real.log_inv q65) (HeckeWeil.Money.NormLemma.qp_pos 0 24)
     (HeckeWeil.Money.DB.powLog q5 2) (HeckeWeil.Money.DB.powLog q103 2) (Real.log_inv q101) (HeckeWeil.Money.DB.mulScale 99 0 q7) :); have q562 := (HeckeWeil.Money.protectCut _ q58 (HeckeWeil.Money.relax _ _ q561) :);
     (HeckeWeil.Money.badPair _ _ q52 q562 :)
   exact Classical.byContradiction q563)

namespace Primer

variable [PriceTheory] {Y Z : c.Flag} (h : c.Primer w J N Y Z)
include h
local notation "Yc" => clip Y (-C0) C0

set_option maxHeartbeats 4000000 in
lemma shift (fine : u.P ^ (100*A) ≤ N) (spec : SpecsV w J c.l s T)
    {ev sh} (hit : s.Realizes ev sh c.tag) (hm : m ∈ ev) :
    ∃ g a, (∀ σ, g σ ∈ c.l.safe) ∧
      (fun _ => c.l.shift (sh m)) * π = g * c.ripple m a ∧
      dist (iris (c.printFlag N T Z)) (iris (c.P.route g Yc)) ≤ 7 * c.mist := by
  obtain ⟨F,many,can⟩ := hit.branches m hm
  choose X U G V g a el pool pu au pg ag translate transit safe gate finish
    using fun σ => branch spec σ _ _ (can σ)
  have sp : c.Splice w J s m T X :=
    ⟨V,U,G,⟨translate⟩, ⟨c.operator spec,pu,au⟩, ⟨⟨el,pool⟩,pg,ag⟩, transit⟩
  have approx := h.ends s X g F many el finish
  refine ⟨g,a,safe,funext gate,?_⟩
  refine (dist_triangle4 _ (iris (c.printFlag N X Z)) (iris (unwarp (c.P.act X) Yc)) _).trans ?_
  refine (add_le_add (add_le_add (h.splice fine sp) (iris_small ?_)) (iris_small ?_)).trans_eq
    (by ring)
  · rw [printFlag, dist_unwarp, dist_comm]
    exact h.close_work
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _
     have q2 := @Flag._proof_1 qi1 qi2 u d c
     have q3 := @Cut._proof_1 qi1 qi2 u d c
     have q4 := @Flag._proof_2 qi1 qi2 u d c
     have q5 := @WC.cFull (FinPlace (ActDataV.script d).K) (Script.wt (ActDataV.script d)) c.S.W
     have q6 := @Cabinet.sound (ActDataV.script d) c.S.toCabinet
     have q7 := @instFThOfFlagTheory (Obj.Cut (P c).obj) qi2
     let q8 := dist (unwarp ((P c).act X) (clip Y (-C0) C0)) (BAction.route (P c).toBAction g (clip Y (-C0) C0))
     let q9 := scale c.q
     let q10 := √q9
     let q12 := Real.log (Nat.cast (Param.r u.base))
     let q13 := HeckeWeil.Money.NormLemma.qp 99 0 * q12
     let q14 := HeckeWeil.Money.scale 1 q13
     let q15 := HeckeWeil.Money.scale 100 q12
     let q16 : ℝ := Nat.cast u.base.t
     let q17 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q16)
     let q18 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q16
     let q22 := q13 ^ HeckeWeil.Money.NormLemma.qp 0 9
     let q24 := q22⁻¹
     let q25 := Real.log (q24 * q9)
     let q26 := Real.log q24
     let q27 := Real.log q9
     let q29 := Real.log (q8 ^ 2)
     let q32 := Real.log q10
     let q36 := Real.log q16
     let q44 := q13 ^ HeckeWeil.Money.NormLemma.qp 0 24
     let q45 := q44⁻¹
     let q46 := q45 * q10
     let q50 := Real.log q22
     let q53 := Real.log q8
     let q55 := Real.log q45
     let q56 := Real.log q44
     have q59 := HeckeWeil.Money.payLeaf 4096000000 4096000000 q56
     have q60 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q59
     let q61 := Real.log q13
     let q62 := HeckeWeil.Money.scale 204800000 q61
     let q63 := HeckeWeil.Money.scale 4096000000 q32
     let q64 := q63 + HeckeWeil.Money.scale 2048000000 q27
     let q65 := HeckeWeil.Money.scale 4096000000 q55 + q64
     have q66 := HeckeWeil.Money.payLeft _ _ _ q65 _ (HeckeWeil.Money.payRight _ _ _ q62 _ q60)
     let q67 := Real.log q12
     let q68 := HeckeWeil.Money.scale 40960000 q67
     let q69 := HeckeWeil.Money.scale 81920000 (Real.log 1) + q68
     let q70 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q69
     let q71 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q70
     let q72 := Real.log q46
     let q73 := HeckeWeil.Money.scale 4096000000 q72
     let q74 := HeckeWeil.Money.scale 2048000000 q29
     let q75 := HeckeWeil.Money.scale 2048000000 q50
     let q76 := HeckeWeil.Money.scale 2048000000 q26
     let q77 := HeckeWeil.Money.scale 2048000000 q25
     let q78 := q75 + (q76 + q77)
     let q79 := q73 + (q74 + HeckeWeil.Money.scale 4096000000 q53) + q78
     let q80 := Real.log q18
     let q81 := HeckeWeil.Money.scale 40960000 q80
     let q82 := HeckeWeil.Money.scale 40960000 q36
     let q83 := q81 + q82
     let q84 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83
     let q85 := q84 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q86 := q79 + q85
     have q87 := HeckeWeil.Money.payLeft _ _ _ q86 _ (HeckeWeil.Money.payRight _ _ _ q71 _ q66)
     let q88 := HeckeWeil.Money.scale 8192000000 q56
     let q89 := q62 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q88)
     have q90 := HeckeWeil.Money.payRight _ _ _ q89 _ (@HeckeWeil.Money.payLeft 4096000000 _ _ q64 q55 (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q55))
     have q91 := HeckeWeil.Money.payLeft _ _ _ q86 _ (HeckeWeil.Money.payRight _ _ _ q71 _ q90)
     have q93 := HeckeWeil.Money.payLeft _ _ _ q78 _ (@HeckeWeil.Money.payRight 4096000000 _ _ q73 q53 (@HeckeWeil.Money.payRight 4096000000 _ _ q74 q53 (@HeckeWeil.Money.payLeaf 0 4096000000 q53)))
     let q94 := HeckeWeil.Money.scale 8192000000 q55
     let q95 := q94 + q64
     let q96 := q89 + q95
     let q97 := q71 + q96
     have q98 := HeckeWeil.Money.payRight _ _ _ q97 _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q93)
     let q99 := HeckeWeil.Money.scale 0 q53
     let q100 := q74 + q99
     have q101 := HeckeWeil.Money.payScale 2048000000 2 (q97 + (q73 + q100 + q78 + q85)) (q97 + q86) q53 q98
     have q102 := HeckeWeil.Money.payLeft _ _ _ q78 _ (@HeckeWeil.Money.payRight 2048000000 q100 _ q73 q29 (@HeckeWeil.Money.payLeft 2048000000 q74 _ q99 q29 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 q29)))
     have q103 := HeckeWeil.Money.payRight _ _ _ q97 _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q102)
     let q105 := HeckeWeil.Money.scale 4096000000 q29 + q99
     let q106 := q73 + q105
     have q107 := HeckeWeil.Money.payRight _ _ _ q106 _ (@HeckeWeil.Money.payRight 2048000000 _ _ q75 q26 (@HeckeWeil.Money.payLeft 2048000000 _ q76 q77 q26 (@HeckeWeil.Money.payLeaf 0 2048000000 q26)))
     have q108 := HeckeWeil.Money.payRight _ _ _ q97 _ (HeckeWeil.Money.payLeft _ _ _ q85 _ q107)
     let q109 := HeckeWeil.Money.scale 0 q26
     let q110 := q109 + q77
     have q111 := HeckeWeil.Money.payLeft _ _ _ q110 _ (HeckeWeil.Money.payLeaf 0 2048000000 q50)
     have q112 := HeckeWeil.Money.payLeft _ _ _ q85 _ (HeckeWeil.Money.payRight _ _ _ q106 _ q111)
     have q113 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q97 _ q112)
     have q115 := HeckeWeil.Money.payLeaf 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q116 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q115
     have q117 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payLeft _ _ _ q70 _ q116)
     let q118 := HeckeWeil.Money.scale 0 q50
     let q119 := q106 + (q118 + q110)
     let q120 := q119 + q85
     let q121 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q70 + q96
     let q122 := q121 + q120
     have q123 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q122 (q97 + q120) 1 (HeckeWeil.Money.payLeft _ _ _ q120 _ q117)
     have q124 := HeckeWeil.Money.payLeaf 40960000 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1) _ q124
     have q126 := HeckeWeil.Money.payLeft _ _ _ q96 _ (HeckeWeil.Money.payLeft _ _ _ q70 _ q125)
     have q127 := HeckeWeil.Money.payScale 40960000 1 q122 (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 81920000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q70 + q96 + q120)
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q120 _ q126)
     have q129 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q130 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q129
     have q131 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q84 _ q130)
     have q135 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log 1)
     have q136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ q68 _ q135)
     have q137 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q136
     have q138 := HeckeWeil.Money.payLeft _ _ _ (q119 + (q84 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))) _ (HeckeWeil.Money.payLeft _ _ _ q96 _ q137)
     have q140 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q141 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q140
     have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q141
     have q143 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q84 _ q142)
     let q144 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (HeckeWeil.Money.scale 163840000 (Real.log 1) + q68))
     let q145 := q144 + q96
     let q146 := q119 + (q84 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q147 := HeckeWeil.Money.payScale 40960000 1 (q145 + q146) (q145 + (q119 + (q84 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q145 _ q143)
     have q148 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have q149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q148
     have q150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q149
     have q151 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q84 _ q150)
     have q152 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q147 (HeckeWeil.Money.payRight _ _ _ q145 _ q151)
     have q153 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q154 := HeckeWeil.Money.payRight _ _ _ q62 _ (HeckeWeil.Money.payLeft _ _ _ q88 _ q153)
     have q155 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payLeft _ _ _ q95 _ q154)
     have q157 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     let q158 := HeckeWeil.Money.scale 122880000 (Real.log 1) + q68
     have q159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q158 _ q157)
     let q160 := q62 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q88)
     let q161 := q160 + q95
     have q162 := HeckeWeil.Money.payLeft _ _ _ q146 _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q159)
     let q163 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q158)
     let q164 := q163 + q161
     have q165 := HeckeWeil.Money.payScale 40960000 2 (q164 + q146) (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q158) + q161 + q146) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q162
     have q166 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
     have q167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318617640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ q68 _ q166)
     have q168 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q167
     have q169 := HeckeWeil.Money.payLeft _ _ _ q146 _ (HeckeWeil.Money.payLeft _ _ _ q161 _ q168)
     have q170 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q148
     have q171 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q170
     have q172 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q84 _ q171)
     have q175 := HeckeWeil.Money.payRight _ _ _ q160 _ (@HeckeWeil.Money.payRight 2048000000 _ q64 q94 q27 (@HeckeWeil.Money.payRight 2048000000 _ _ q63 q27 (@HeckeWeil.Money.payLeaf 0 2048000000 q27)))
     let q176 := q84 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0
       (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     let q177 := q119 + q176
     have q178 := HeckeWeil.Money.payLeft _ _ _ q177 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q175)
     have q179 := HeckeWeil.Money.payLeaf 4096000000 4096000000 q32
     let q180 := HeckeWeil.Money.scale 0 q27
     have q181 := HeckeWeil.Money.payRight _ _ _ q94 _ (HeckeWeil.Money.payLeft _ _ _ q180 _ q179)
     have q182 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q181)
     let q183 := HeckeWeil.Money.scale 8192000000 q32
     let q184 := q163 + (q160 + (q94 + (q183 + q180)))
     have q185 := HeckeWeil.Money.payScale 2048000000 2 (q163 + (q160 + (q94 + (q63 + q180))) + q177) (q184 + q177) q32 (HeckeWeil.Money.payLeft _ _ _ q177 _ q182)
     have q187 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payLeaf 0 2048000000 q25)
     have q188 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q187)
     have q189 := HeckeWeil.Money.payRight _ _ _ q184 _ (HeckeWeil.Money.payLeft _ _ _ q176 _ q188)
     let q190 := HeckeWeil.Money.scale 0 q25
     have q191 := HeckeWeil.Money.payLeft _ _ _ q190 _ (HeckeWeil.Money.payLeaf 0 2048000000 q26)
     have q192 := HeckeWeil.Money.payRight _ _ _ q106 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q191)
     have q193 := HeckeWeil.Money.payRight _ _ _ q184 _ (HeckeWeil.Money.payLeft _ _ _ q176 _ q192)
     have q194 := HeckeWeil.Money.payRight _ _ _ q160 _ (@HeckeWeil.Money.payRight 2048000000 _ _ q94 q27 (@HeckeWeil.Money.payRight 2048000000 q180 _ q183 q27 (@HeckeWeil.Money.payLeaf 0 2048000000 q27)))
     let q195 := q76 + q190
     let q196 := q106 + (q118 + q195) + q176
     have q197 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q194)
     have q199 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q59
     let q200 := q94 + (q183 + HeckeWeil.Money.scale 2048000000 q27)
     have q201 := HeckeWeil.Money.payLeft _ _ _ q200 _ (HeckeWeil.Money.payRight _ _ _ q62 _ q199)
     have q202 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q201)
     let q203 := HeckeWeil.Money.scale 4096000000 q56
     let q204 := HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q203
     let q205 := q163 + (q62 + q204 + q200) + q196
     have q206 := HeckeWeil.Money.payScale 163840000 25 q205 (q163 + (q160 + q200) + q196) q56 q202
     have q207 := HeckeWeil.Money.payRight _ _ _ q163 _ (@HeckeWeil.Money.payLeft 163840000 _ _ q200 q61 (@HeckeWeil.Money.payLeft 163840000 q62 _ q204 q61 (@HeckeWeil.Money.payLeaf 204800000 163840000 q61)))
     let q208 := q163 + (HeckeWeil.Money.scale 368640000 q61 + q204 + q200) + q196
     have q209 := HeckeWeil.Money.payScale 163840000 1 q205 q208 q61 (HeckeWeil.Money.payLeft _ _ _ q196 _ q207)
     have q213 := HeckeWeil.Money.payRight _ _ _ q163 _ (@HeckeWeil.Money.payLeft 204800000 _ _ q200 q61 (@HeckeWeil.Money.payLeft 204800000 _ _ q204 q61 (@HeckeWeil.Money.payLeaf 163840000 204800000 q61)))
     let q214 := HeckeWeil.Money.scale 163840000 q61
     let q215 := q214 + q204 + q200
     let q216 := q163 + q215
     let q217 := q216 + q196
     have q218 := HeckeWeil.Money.payScale 204800000 1 q217 q208 q61 (HeckeWeil.Money.payLeft _ _ _ q196 _ q213)
     have q219 := HeckeWeil.Money.payRight _ _ _ q216 _ (@HeckeWeil.Money.payLeft 2048000000 _ _ q176 q50 (@HeckeWeil.Money.payRight 2048000000 _ _ q106 q50 (@HeckeWeil.Money.payLeft 2048000000 q118 q75 q195 q50
       (HeckeWeil.Money.payLeaf 0 2048000000 q50))))
     let q220 := q75 + q195
     let q221 := q106 + q220 + q176
     have q222 := HeckeWeil.Money.payScale 204800000 10 q217 (q216 + q221) q50 q219
     have q224 := HeckeWeil.Money.payRight _ _ _ q214 _ (HeckeWeil.Money.payLeft _ _ _ q203 _ q153)
     let q225 := HeckeWeil.Money.scale 122880000 (Real.log 1) + HeckeWeil.Money.scale 0 q67
     let q226 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q225
     let q227 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q226
     have q228 := HeckeWeil.Money.payRight _ _ _ q227 _ (HeckeWeil.Money.payLeft _ _ _ q200 _ q224)
     have q229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 40960000 q67)
     have q230 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q229
     have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q230
     have q232 := HeckeWeil.Money.payLeft _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q215 _ q231)
     have q233 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q221 _ q228) q232
     let q234 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q203
     have q235 := HeckeWeil.Money.payLeft _ _ _ q234 _ (HeckeWeil.Money.payLeaf 163840000 40960000 q61)
     have q236 := HeckeWeil.Money.payRight _ _ _ q227 _ (HeckeWeil.Money.payLeft _ _ _ q200 _ q235)
     have q243 := fun (q237 : 0 < q22) (q238 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q239 : 0 ≤ q13) => have q242 := (fun (q240 : q13 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.rpZeroPos _ _ q238 q239 q240) q237 :);
       (HeckeWeil.Money.refuteLe _ _ q242 :)
     let q246 := q62 + q234
     have q247 := HeckeWeil.Money.payRight _ _ _ q246 _ (@HeckeWeil.Money.payLeft 4096000000 _ q94 q64 q55 (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q55))
     have q248 := HeckeWeil.Money.payLeft _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q227 _ q247)
     have q249 := HeckeWeil.Money.payRight _ _ _ q246 _ (@HeckeWeil.Money.payRight 4096000000 q64 _ q94 q32 (@HeckeWeil.Money.payLeft 4096000000 q63 q183 _ q32 q179))
     have q250 := HeckeWeil.Money.payLeft _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q227 _ q249)
     have q251 := HeckeWeil.Money.payLeft _ _ _ q176 _ (@HeckeWeil.Money.payLeft 4096000000 q106 _ q220 q72 (@HeckeWeil.Money.payLeft 4096000000 q73 _ q105 q72 (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q72)))
     let q252 := q246 + q65
     let q253 := q227 + q252
     have q259 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     let q260 := HeckeWeil.Money.scale 0 q36
     have q261 := HeckeWeil.Money.payLeft _ _ _ (q81 + q260) _ q259
     have q262 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q261
     let q263 := HeckeWeil.Money.scale 8192000000 q72
     let q264 := q263 + q105 + q220
     have q265 := HeckeWeil.Money.payRight _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q264 _ q262)
     have q266 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payLeaf 0 40960000 q36)
     have q267 := HeckeWeil.Money.payRight 40960000 (q81 + q260) q83 (HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q36 q266
     have q268 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q267
     have q269 := HeckeWeil.Money.payRight _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q264 _ q268)
     have q270 := HeckeWeil.Money.payLeft _ _ _ q260 _ (HeckeWeil.Money.payLeaf 40960000 40960000 q80)
     have q271 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q270
     have q272 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q271
     have q273 := HeckeWeil.Money.payRight _ _ _ q253 _ (HeckeWeil.Money.payRight _ _ _ q264 _ q272)
     have q277 := HeckeWeil.Money.payLeaf 0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
     have q278 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q277
     have q279 := HeckeWeil.Money.payLeft _ _ _ q252 _ (HeckeWeil.Money.payLeft _ _ _ q226 _ q278)
     let q280 := HeckeWeil.Money.scale 81920000 q80
     let q281 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q280 + q260)
     let q282 := q264 + (q281 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     let q283 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q226 + q252 + q282
     have q284 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 6931 q283 (q253 + q282) 1 (HeckeWeil.Money.payLeft _ _ _ q282 _ q279)
     have q285 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q225 _ q285)
     have q287 := HeckeWeil.Money.payLeft _ _ _ q282 _ (HeckeWeil.Money.payLeft _ _ _ q252 _ q286)
     let q288 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002637071440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q225) + q252 + q282
     have q289 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131853572 10000 q283 q288 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q287
     have q290 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318345510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q225 _ q290)
     have q292 := HeckeWeil.Money.payLeft _ _ _ q282 _ (HeckeWeil.Money.payLeft _ _ _ q252 _ q291)
     let q293 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318725930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q225
     let q294 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q293 + q252 + q282
     have q295 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 10000 q294 q288 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q292
     have q296 := HeckeWeil.Money.payLeaf 0 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1
     have q297 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q296
     have q298 := HeckeWeil.Money.payLeft _ _ _ q252 _ (HeckeWeil.Money.payLeft _ _ _ q293 _ q297)
     let q299 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q293 + q252 + q282
     have q300 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000131834551 6932 q294 q299 1 (HeckeWeil.Money.payLeft _ _ _ q282 _ q298)
     have q303 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 190210000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q304 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q225 _ q303)
     have q305 := HeckeWeil.Money.payLeft _ _ _ q282 _ (HeckeWeil.Money.payLeft _ _ _ q252 _ q304)
     let q306 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q226 + q252
     let q307 := q306 + q282
     have q308 := HeckeWeil.Money.payScale 10000 19021 q307 q299 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q305
     have q309 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q140
     have q310 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q309
     have q311 := HeckeWeil.Money.payRight _ _ _ q264 _ (HeckeWeil.Money.payRight _ _ _ q281 _ q310)
     have q312 := HeckeWeil.Money.payScale 10000 4096 q307 (q306 + (q264 + (q281 + (HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q306 _ q311)
     have q313 := HeckeWeil.Money.payRight _ _ _ q280 _ (HeckeWeil.Money.payLeaf 0 40960000 q36)
     have q314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q313
     have q315 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q314
     have q316 := HeckeWeil.Money.payRight _ _ _ q306 _ (HeckeWeil.Money.payRight _ _ _ q264 _ q315)
     have q318 := HeckeWeil.Money.payRight _ _ _ q263 _ (@HeckeWeil.Money.payLeft 2048000000 q74 _ q99 q29 (@HeckeWeil.Money.payLeaf 2048000000 2048000000 q29))
     let q319 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q280 + q82) + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have q320 := HeckeWeil.Money.payLeft _ _ _ q319 _ (HeckeWeil.Money.payLeft _ _ _ q220 _ q318)
     have q321 := HeckeWeil.Money.payRight _ _ _ (q263 + q100) _ (@HeckeWeil.Money.payRight 2048000000 q195 _ q75 q25 (@HeckeWeil.Money.payRight 2048000000 q190 q77 q76 q25 (HeckeWeil.Money.payLeaf 0 2048000000 q25)))
     have q322 := HeckeWeil.Money.payRight _ _ _ q306 _ (HeckeWeil.Money.payLeft _ _ _ q319 _ q321)
     have q325 := HeckeWeil.Money.payLeft _ _ _ q319 _ (@HeckeWeil.Money.payLeft 4096000000 _ _ q78 q72 (@HeckeWeil.Money.payLeft 4096000000 q73 q263 q100 q72 (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q72)))
     have q328 := HeckeWeil.Money.payLeft _ _ _ q82 _ (HeckeWeil.Money.payLeaf 40960000 40960000 q80)
     have q329 := HeckeWeil.Money.payRight 40960000 q83 (q280 + q82) (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) q80 q328
     have q330 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q329
     have q331 := HeckeWeil.Money.payRight _ _ _ q306 _ (HeckeWeil.Money.payRight _ _ _ q79 _ q330)
     have q333 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
     have q334 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
       (HeckeWeil.Money.payLeft _ _ _ q68 _ q333)
     have q335 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q334
     let q336 := q79 + (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q83 + (HeckeWeil.Money.scale 40960000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q337 := HeckeWeil.Money.payLeft _ _ _ q336 _ (HeckeWeil.Money.payLeft _ _ _ q252 _ q335)
     have q338 := HeckeWeil.Money.payLeft _ _ _ q336 _ (@HeckeWeil.Money.payLeft 81920000 _ q71 q252 _ (@HeckeWeil.Money.payRight 81920000 _ q70 _ _ (@HeckeWeil.Money.payLeft 81920000 _ _ q69 _ q157)))
     let q339 := q71 + q252
     have q340 := HeckeWeil.Money.payScale 40960000 2 (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000913877107532 1 + HeckeWeil.Money.scale 40960000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001318535720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q69) + q252 + q336) (q339 + q336) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q338
     have q341 := HeckeWeil.Money.payRight _ _ _ q339 _ (@HeckeWeil.Money.payRight 40960000 _ q85 q79 _ (@HeckeWeil.Money.payLeft 40960000 _ q84 _ _ (@HeckeWeil.Money.payLeft 40960000 _ _ q83 _ q259)))
     have q347 := fun (q11 : q14 = q15 → q17 = q18 → 0 < q13 → q12 ≤ q17 → 0 < q18) (q19 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (q20 : q18 ≤ q12) (q21 : 0 < q22) (q23 : q25 = q26 + q27) (q28 : q29 ≤ q25) (q30 : q12 ≤ q17) (q31 : HeckeWeil.Money.scale 2 q32 = q27) (q33 : q17 = q18) (q34 : 0 < q10) (q35 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q36) (q37 : HeckeWeil.Money.scale 19021 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q38 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q39 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
       (q40 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q41 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
       (q42 : Real.log 1 = 0) (q43 : q46 < q8) (q47 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q48 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q49 : q26 = -q50) (q51 : 0 < HeckeWeil.Money.NormLemma.qp 0 9) (q52 : q29 = HeckeWeil.Money.scale 2 q53) (q54 : q55 = -q56) (q57 : q14 = q15) => have q92 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q87) q91
       (@HeckeWeil.Money.flipEq q55 _ q54) :); have q104 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q101 q103 (@HeckeWeil.Money.flipEq q29 _ q52) :); have q114 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q108 q113
       (@HeckeWeil.Money.weakenEq q26 _ q49) :); have q128 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q123 q127 (@HeckeWeil.Money.flipEq _ _ q48) :); have q132 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q120 _ q126)
       (HeckeWeil.Money.payRight _ _ _ q121 _ q131) (@HeckeWeil.Money.flipEq _ _ q47) :); have q133 := (HeckeWeil.Money.stepLL _ _ _ q114 (HeckeWeil.Money.stepLL _ _ _ q128 q132) :); have q134 := (HeckeWeil.Money.stepLL _ _ _
       (HeckeWeil.Money.stepLL _ _ _ q92 q104) q133 :); have q139 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 81920000 _) q138 (HeckeWeil.Money.flipEq _ _ q42) :); have q156 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q152
       (HeckeWeil.Money.payLeft _ _ _ q146 _ q155) (@HeckeWeil.Money.flipEq _ _ q39) :); have q173 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q165 q169) (HeckeWeil.Money.payRight _ _ _ q164 _ q172)
       (@HeckeWeil.Money.flipEq _ _ q38) :); have q174 := (HeckeWeil.Money.stepLL _ _ _ q139 (HeckeWeil.Money.stepLL _ _ _ q156 q173) :); have q186 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q178 q185 (@HeckeWeil.Money.flipEq _ q27 q31) :);
       have q198 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q189 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q193 q197) (@HeckeWeil.Money.weakenEq q25 _ q23) :); have q301 := (HeckeWeil.Money.stepTT _ _ _
       (HeckeWeil.Money.payLt _ _ _ _ _ _ q284 q289 q41) (HeckeWeil.Money.payLt _ _ _ _ _ _ q295 q300 q40) :); have q317 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 40960000 _ _ q306 _
       (@HeckeWeil.Money.payRight 40960000 _ _ q264 _ (@HeckeWeil.Money.payRight 40960000 _ _ q281 _ q130))) q316 q35 :); have q323 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q306 _ q320) q322 q28 :);
       have q324 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q308 q312 q37) (HeckeWeil.Money.stepLL _ _ _ q317 q323) :); have q342 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q337
       (HeckeWeil.Money.payPlus _ _ _ _ _ _ q340 q341) q19 :); have q346 := (fun (q58 : 0 ≤ q13) => have q210 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q206 q209 (@HeckeWeil.Money.weakenEq _ _ (@HeckeWeil.Money.DB.rpQ q13 0 24 q58)) :);
       have q211 := (HeckeWeil.Money.stepLL _ _ _ q186 (HeckeWeil.Money.stepLL _ _ _ q198 q210) :); have q212 := (HeckeWeil.Money.stepLL _ _ _ q134 (HeckeWeil.Money.stepLL _ _ _ q174 q211) :);
       have q223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q218 q222 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.rpQ q13 0 9 q58)) :); have q244 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q243 q21 q51 q58) :);
       have q245 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q233 (HeckeWeil.Money.payLeft _ _ _ q221 _ q236) (HeckeWeil.Money.flipEq _ _ q244) :); have q254 := (HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 24)
       (HeckeWeil.Money.protectCut _ q243 q21 q51 q58) :); have q255 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q44) q254 :); have q256 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q255 q34) :);
       have q257 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q248 q250) (HeckeWeil.Money.payRight _ _ _ q253 _ q251) (HeckeWeil.Money.flipEq _ _ q256) :); have q258 := (HeckeWeil.Money.stepLL _ _ _ q223
       (HeckeWeil.Money.stepLL _ _ _ q245 q257) :); have q274 := (q11 q57 q33 (HeckeWeil.Money.protectCut _ q243 q21 q51 q58) q30 :); have q275 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q274) :);
       have q276 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q265 q269) q273 q275 :); have q302 := (HeckeWeil.Money.stepLT _ _ _ q258 (HeckeWeil.Money.stepLT _ _ _ q276 q301) :);
       have q326 := (HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.DB.mulPP _ _ q255 q34) q43 :); have q327 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q306 _ q325)
       (@HeckeWeil.Money.payRight 4096000000 _ _ q306 q53 (@HeckeWeil.Money.payLeft 4096000000 _ q79 q319 q53 q93)) q326 :); have q332 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q331 (@HeckeWeil.Money.payLeft 40960000 q306 _ _ q67
       (@HeckeWeil.Money.payLeft 40960000 _ _ q252 q67 (@HeckeWeil.Money.payRight 40960000 q226 _ _ q67 q230))) (@HeckeWeil.Money.Bridge.cmpLe _ q18 q80 (@HeckeWeil.Money.Bridge.right q18) _ q12 q67
       (@HeckeWeil.Money.Bridge.right q12) q274 q20) :); have q343 := (HeckeWeil.Money.stepTL _ _ _ q327 (HeckeWeil.Money.stepLL _ _ _ q332 q342) :); have q344 := (HeckeWeil.Money.stepTT _ _ _ q302
       (HeckeWeil.Money.stepLT _ _ _ q324 q343) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q212 q344) :) :); (HeckeWeil.Money.refuteLe _ _ q346 :)
     let q353 := HeckeWeil.Money.scale 0 q13
     let q354 := HeckeWeil.Money.scale 100 q18
     let q355 := q354 + HeckeWeil.Money.scale 100 q17
     let q356 := q15 + q353 + q355
     have q357 := HeckeWeil.Money.payScale 1 1 q356 (q15 + q14 + q355) q13 (@HeckeWeil.Money.payLeft 1 _ _ _ q13 (@HeckeWeil.Money.payRight 1 _ q14 q15 q13 (@HeckeWeil.Money.payLeaf 0 1 q13)))
     let q358 := HeckeWeil.Money.scale 200 q12 + q353
     have q359 := HeckeWeil.Money.payScale 1 100 q356 (q358 + q355) q12 (@HeckeWeil.Money.payLeft 100 _ _ q355 q12 (@HeckeWeil.Money.payLeft 100 q15 _ q353 q12 (@HeckeWeil.Money.payLeaf 100 100 q12)))
     have q361 := HeckeWeil.Money.payRight _ _ _ q354 _ (HeckeWeil.Money.payLeaf 0 100 q17)
     let q362 := HeckeWeil.Money.scale 0 q17
     have q363 := HeckeWeil.Money.payLeft _ _ _ q362 _ (HeckeWeil.Money.payLeaf 100 100 q18)
     let q365 := HeckeWeil.Money.scale 200 q18 + q362
     have q366 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200 q12) _ (HeckeWeil.Money.payLeaf 0 1 q13)
     have q372 := fun (q348 : q14 = q15) (q349 : q17 = q18) (q350 : 0 < q13) (q351 : q12 ≤ q17) => have q360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q357 q359 (HeckeWeil.Money.weakenEq _ _ q348) :);
       have q364 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q358 _ q361) (HeckeWeil.Money.payRight _ _ _ q358 _ q363) (HeckeWeil.Money.weakenEq _ _ q349) :); have q367 := (HeckeWeil.Money.payLt _ _ _ _ _ _
       (HeckeWeil.Money.payZero 1 (q358 + q365)) (HeckeWeil.Money.payLeft _ _ _ q365 _ q366) q350 :); have q368 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 100 _ _ _ q12 (@HeckeWeil.Money.payLeft 100 q15 _ q14 q12
       (@HeckeWeil.Money.payLeaf 100 100 q12))) (@HeckeWeil.Money.payRight 100 _ q355 _ q17 q361) q351 :); have q371 := (fun (q352 : q18 ≤ 0) => have q369 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ q18 _
       (@HeckeWeil.Money.payRight 100 _ q365 _ q18 q363) (@HeckeWeil.Money.payZero 100 _) q352) q368 :); have q370 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q360 q364) (HeckeWeil.Money.stepTL _ _ _ q367 q369) :);
       (HeckeWeil.Money.crash _ q370 :) :); (HeckeWeil.Money.refuteLe _ _ q371 :)
     have q373 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q379 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have q383 := fun (q374 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q375 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q377 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q374 :);
       have q378 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
       (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q375 :); have q382 := (fun (q376 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have q380 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q379 q376 :);
       have q381 := (HeckeWeil.Money.stepTT _ _ _ q377 (HeckeWeil.Money.stepTT _ _ _ q378 q380) :); (HeckeWeil.Money.crash _ q381 :) :); (HeckeWeil.Money.refuteLt _ _ q382 :)
     have q384 := HeckeWeil.Money.protectCut _ q383 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q385 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q373 2) HeckeWeil.Money.DB.onePos q384
     have q389 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q17) _ (HeckeWeil.Money.payLeaf 0 1 q18)
     have q390 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q12) _ q389
     have q391 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q18) _ (HeckeWeil.Money.payLeaf 1 1 q17)
     have q392 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q12) _ q391
     have q397 := fun (q386 : q17 = q18) (q387 : q17 ≤ q12) => have q393 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q390 q392 (HeckeWeil.Money.flipEq _ _ q386) :); have q396 := (fun (q388 : q12 < q18) =>
       have q394 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q17 q12 q392 (@HeckeWeil.Money.payLeft 1 _ _ _ q12 (@HeckeWeil.Money.payLeaf 1 1 q12)) q387) (@HeckeWeil.Money.payLt 0 _ _ _ q12 q18
       (@HeckeWeil.Money.payLeft 1 _ _ _ q12 (@HeckeWeil.Money.payLeaf 1 1 q12)) q390 q388) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q393 q394) :) :); (HeckeWeil.Money.refuteLt _ _ q396 :)
     have q398 := HeckeWeil.Money.NormLemma.ticomm q16 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q399 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q400 := HeckeWeil.Money.DB.rpPos _ q16 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q401 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
     have q402 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q16 q16
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q16)))
     have q403 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q401 q402) (Param.r_eq u.base)
     have q404 := HeckeWeil.Money.DB.logPosLe _ _ q400 (HeckeWeil.Money.flipEq _ _ q403)
     have q405 := HeckeWeil.Money.protectCut _ q397 (HeckeWeil.Money.DB.rpLog _ _ _ q398 q399) q404
     have q412 := fun (q408 : q13 ≤ 0) => have q411 := (fun (q409 : 0 < q12) => have q410 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q12) q409 :); (HeckeWeil.Money.absurdLt _ _ q410 q408 :) :);
       (HeckeWeil.Money.refuteLt _ _ q411 :)
     have q415 := fun (q406 : 0 < q12) => have q414 := (fun (q407 : q13 ≤ 0) => HeckeWeil.Money.badPair _ _ q406 (HeckeWeil.Money.protectCut _ q412 q407) :); (HeckeWeil.Money.refuteLe _ _ q414 :)
     have q416 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q417 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q418 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q417
     have q419 := HeckeWeil.Money.NormLemma.tr _ _ _ q418 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q420 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q419
     have q421 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q420) (HeckeWeil.Money.NormLemma.rr q16)
     have q422 := HeckeWeil.Money.Translate.yes _ _ q421 (Param.t_big u.base)
     have q423 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q422
     have q424 := HeckeWeil.Money.DB.mulPP _ _ (@HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q373 2) HeckeWeil.Money.DB.onePos q384) q423
     have q425 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q18) _ _ _ (HeckeWeil.Money.Bridge.right q12) q424 q405
     have q426 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 9) (HeckeWeil.Money.protectCut _ q415 q425)
     have q427 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q22) q426
     have q428 := HeckeWeil.Money.DB.mulPP _ _ q427 (scale_pos c.q)
     have q429 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 24) (HeckeWeil.Money.protectCut _ q415 q425)
     have q430 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q44) q429
     have q431 := HeckeWeil.Money.DB.mulPP _ _ q430 (HeckeWeil.Money.DB.sqrtP _ (scale_pos c.q))
     have q432 := (by norm_num : (@Eq ℝ (Nat.cast 4 / 10 ^ 2) (Nat.cast 4 * (10 ^ 2)⁻¹) :))
     have q433 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q434 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
     have q435 := HeckeWeil.Money.NormLemma.tr _ _ _ q434 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
     have q436 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q433 q435)
     have q437 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q436) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
     have q438 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q437
     have q439 := HeckeWeil.Money.NormLemma.qp_mul 3 0 0 99 0 24 rfl
     have q440 := HeckeWeil.Money.NormLemma.tr _ _ _ q432 (HeckeWeil.Money.NormLemma.tr _ _ _ q438 q439)
     have q441 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 4 2) q440
     have q442 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q13 (@HeckeWeil.Money.NormLemma.co₂ _ q12 q12 _ _ (@HeckeWeil.Money.NormLemma.rr q12) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q12 _)) q441
     have q443 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q10) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q442)
     have q444 := HeckeWeil.Money.NormLemma.tr _ _ _ q443 (HeckeWeil.Money.NormLemma.ticomm q10 q45)
     have q445 := HeckeWeil.Money.Translate.rdiv q10 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.04)
     have q446 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q10 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q12 * 100) 0.04))) _ q445 q444
     have q447 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q446
     have q450 := (by norm_num : (@Eq ℝ (Nat.cast 1 / 10 ^ 1) (Nat.cast 1 * (10 ^ 1)⁻¹) :))
     have q451 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ 1 (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 0)
     have q452 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 0
     have q453 := HeckeWeil.Money.NormLemma.po1 (HeckeWeil.Money.NormLemma.qp 9 0)
     have q454 := HeckeWeil.Money.NormLemma.tr (@HPow.hPow ℝ ℝ ℝ _ (HeckeWeil.Money.NormLemma.qp 9 0) 1) _ _ q452 q453
     have q455 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q451 q454)
     have q456 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q455) (HeckeWeil.Money.NormLemma.qp_inv 9 0)
     have q457 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q456
     have q458 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 9)
     have q459 := HeckeWeil.Money.NormLemma.tr _ _ _ q450 (HeckeWeil.Money.NormLemma.tr _ _ _ q457 q458)
     have q460 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 1) q459
     have q461 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q13 (@HeckeWeil.Money.NormLemma.co₂ _ q12 q12 _ _ (@HeckeWeil.Money.NormLemma.rr q12) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q12 _)) q460
     have q462 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q461)
     have q463 := HeckeWeil.Money.NormLemma.tr _ _ _ q462 (HeckeWeil.Money.NormLemma.ticomm q9 q24)
     have q464 := HeckeWeil.Money.Translate.rdiv q9 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.1)
     have q465 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q9 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q12 * 100) 0.1))) _ q464 q463
     have q466 := HeckeWeil.Money.Translate.r_le _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q8 q8 _ _
       (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat q8 1))) q465
     have q468 := HeckeWeil.Money.stepTL _ _ _ q400 (HeckeWeil.Money.flipEq _ _ q403)
     have q469 := HeckeWeil.Money.DB.logPosLe _ _ q468 (HeckeWeil.Money.weakenEq _ _ q403)
     have q470 := HeckeWeil.Money.DB.sqrtLog _ (HeckeWeil.Money.relax _ _ (scale_pos c.q))
     have q471 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q472 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q474 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.protectCut _ q415 q425)
     have q475 := fun (q1 : @Not (@LE.le ℝ _ q8 (@HDiv.hDiv ℝ ℝ ℝ _ q10 (@HPow.hPow ℝ ℝ ℝ _ (L u) 0.04)))) => have q448 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q447 q1) :);
       have q449 := (HeckeWeil.Money.stepTL _ _ _ q431 (HeckeWeil.Money.relax _ _ q448) :); have q467 := (HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 2 q449) (HeckeWeil.Money.Translate.yes _ _ q466 approx) :);
       have q473 := (HeckeWeil.Money.protectCut _ q347 (HeckeWeil.Money.protectCut _ q372) q385 q405 q426 (HeckeWeil.Money.DB.mulLogP _ _ q428) q467 q469 q470 (HeckeWeil.Money.DB.rpLog _ _ _ q398 q399) (HeckeWeil.Money.DB.sqrtP _
       (scale_pos c.q)) (@HeckeWeil.Money.DB.logPosLe _ q16 (@Real.exp_pos _) q422) q471 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl)
       (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one q448 (@Real.log_exp _) q472 (Real.log_inv q22) (HeckeWeil.Money.NormLemma.qp_pos 0 9)
       (HeckeWeil.Money.DB.powLog q8 2) (Real.log_inv q44) (HeckeWeil.Money.DB.mulScale 99 0 q12) :); (HeckeWeil.Money.badPair _ _ q473 q474 :)
     exact Classical.byContradiction q475)

end Primer
end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
