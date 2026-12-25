-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Activation.Canonical
public import OAI.NumberTheory.ShaAV.SF.Activation.White
import OAI.NumberTheory.ShaFiniteness.Activation.Duty
public import OAI.NumberTheory.ShaAV.SF.Activation.Interface

/- Modified from ShaFiniteness.Activation.FinishCost; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

open Jets MeasureTheory

variable {c} [PriceTheory]

private lemma White.paid {X : c.Cut} (h : c.White X) (hx : c.S.Mask c.slot X) :
    c.S.paid c.S.view c.dose.hist c.slot X ≤
      (actSlot c.q).rate * (c.cash * len X + (actSlot c.q).width * (scale c.q / u.P)) := by
  refine (c.dose.paid_bound hx).trans (mul_le_mul_of_nonneg_left ?_
    (actSlot c.q).rate_pos.le)
  have one (v) : -pair (c.showFlag (c.dose.Q v)) (indic X) ≤
      c.cash * len X + (actSlot c.q).width * (scale c.q / u.P) := by
    linarith only [(abs_le.mp (h.error_charge v)).1]
  refine (Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (one v) (VPlace.weight_pos v).le)).trans_eq ?_
  rw [← Finset.sum_mul, VPlace.sum_weight, one_mul]

lemma White.cost {X : c.Cut} (h : c.White X) (hx : c.S.Mask c.slot X) :
    c.dose.cost c.slot X ≤ c.critical.balance X + scale c.q / u.P := by
  let r := (actSlot c.q).rate
  let m := (actSlot c.q).width
  let e := scale c.q / u.P
  let p := pair (c.dose.quoteOn c.slot) (indic X)
  let b := c.S.paid c.S.view c.dose.hist c.slot X
  have price : c.critical.price X = (c.dose.can c.slot m).price X + b :=
    c.S.price_paid c.S.view c.dose.hist c.slot _ hx.good
  have qp : p ≤ m * e - c.cash * len X :=
    le_sub_iff_add_le.mpr (abs_le.mp h.error_quote).2
  have err : b + r * p ≤ e := calc
    _ ≤ _ := add_le_add (h.paid hx)
      (mul_le_mul_of_nonneg_left qp (actSlot c.q).rate_pos.le)
    _ = (2 * (r*m)) * e := by dsimp [r,m,e]; ring
    _ ≤ e := mul_le_of_le_one_left (by unfold e; (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qqi1 qqi2 _
                                                  have qq7 := fun (qq2 : (ParamV.P u)⁻¹ * scale c.q < 0) (qq3 : 0 ≤ scale c.q) => have qq6 := (fun (qq4 : 0 ≤ (ParamV.P u)⁻¹) => HeckeWeil.Money.absurdLe _ _
                                                    (HeckeWeil.Money.DB.mulNN _ _ qq4 qq3) qq2 :); (HeckeWeil.Money.refuteLe _ _ qq6 :)
                                                  have qq10 := HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 50
                                                  have qq11 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN
                                                    (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.qp_nat 99))
                                                    (@HeckeWeil.Money.NormLemma.rpnat _ 99))
                                                  have qq12 := HeckeWeil.Money.Translate.r_le _ _ _ _ qq11 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
                                                  have qq13 := HeckeWeil.Money.Translate.yes _ _ qq12 (@And.left _ _ (@P_bounds u))
                                                  have qq14 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame (ParamV.P u)) (HeckeWeil.Money.stepLL _ _ _ qq10 qq13)
                                                  have qq15 := fun (qq1 : ¬0 ≤ scale c.q / ParamV.P u) => have qq8 := (HeckeWeil.Money.Translate.no _ _ (@HeckeWeil.Money.Translate.r_le _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
                                                    (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) (@HeckeWeil.Money.NormLemma.ticomm _ _))) qq1 :); have qq9 := (HeckeWeil.Money.protectCut _ qq7
                                                    (HeckeWeil.Money.refuteLe _ _ qq8) (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :); (HeckeWeil.Money.badPair _ _ qq9 qq14 :)
                                                  exact Classical.byContradiction qq15)) (by
      unfold r m
      rw [(actSlot c.q).rate_mul]
      linarith [(actSlot_nu_bounds c.q).2])
  change c.critical.mass - (c.dose.can c.slot m).price X + r * p ≤
    c.critical.mass - c.critical.price X + e
  rw [price]
  linarith only [err]

variable (v : VoucherV d c.q) {J : ArchKitV d.arena} {Y Z : c.Flag}
variable {s : SwitchV d.arena c.M} {T : d.script.Bop}

/-- Cost of the printed flag. -/
lemma Primer.test (h : c.Primer v.w J v.N Y Z) (tensor : c.Tensor)
    (ticket : v.plan.ticket c.S.fee ≤ scale c.q * u.L ^ 4)
    (spec : SpecsV v.w J c.l s T) :
    c.Test (c.printFlag v.N T Z) := by
  have op := c.operator spec
  have m := h.masked_print op.rat
  refine ⟨m.simple, h.cap_print T, m.mem, ?_⟩
  have white (t) : c.White (cut (c.printFlag v.N T Z) t) := by
    obtain ⟨_,_,w⟩ := h.clean_work tensor
    exact white_unwarp (fun _ => (w _).white) op.rat (fun σ => (op.eligible σ).supp) op.bijective _
  refine (tally_mono m.simple m.simple (g := fun X => c.critical.balance X + scale c.q / u.P)
    (fun t _ => White.cost (white t) (m.mem _))).trans ?_
  refine (tally_add m.simple c.critical.balance (fun _ => scale c.q / u.P) _ _).le.trans ?_
  rw [tally_const _ _ (by norm_num [C0])]
  refine (add_le_add (h.canonical v ticket spec) le_rfl).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := scale c.q
   let q3 : ℝ := Nat.cast u.base.t
   let q4 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q3
   let q5 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 q4
   let q6 := q5 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)
   let q7 : ℝ := Nat.cast (Param.r u.base)
   let q8 := q7 ^ 51
   let q9 := Real.log q8
   let q10 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q9
   let q11 := q8 * q2
   let q12 := Real.log q11
   let q13 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q12
   let q14 := q10 + q13
   let q15 := q6 + q14
   let q16 := Real.log q7
   have q17 := HeckeWeil.Money.payLeaf 0 433860017824196540915802624475504469606399999999999999999999999999999999999999999999999999999999996133613065157890105974733331724094368655605760 q16
   have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q17
   have q19 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q18
   let q20 := Real.log q2
   let q21 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q20
   let q22 := q7 ^ 41
   let q23 := Real.log q22
   let q24 := q21 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q23
   let q25 := q22 * q2
   let q26 := Real.log q25
   let q27 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q26
   let q28 := Real.log q16
   let q29 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q28
   let q30 := q27 + q29
   let q31 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q3)
   let q32 := HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 q31
   let q33 := q32 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q34 := Real.log q4
   let q35 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q34
   let q36 := Real.log q3
   let q37 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q36
   let q38 := q37 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q39 := q35 + q38
   let q40 := q33 + q39
   let q41 := q24 + q30 + q40
   have q42 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q19)
   let q43 := HeckeWeil.Money.scale 0 q16
   let q44 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q43 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q45 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 51 (q44 + q15 + q41)
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 433860017824196540915802624475504469606399999999999999999999999999999999999999999999999999999999996133613065157890105974733331724094368655605760 q16 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q15 + q41) q16 q42
   have q46 := HeckeWeil.Money.payRight _ _ _ q44 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q14 _ q6 q9
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q10 _ q13 q9
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q9)))
   have q47 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q7 51)
   have q48 := HeckeWeil.Money.payLe _ _ _ _ _ _ q45 (HeckeWeil.Money.payLeft _ _ _ q41 _ q46) q47
   have q49 := HeckeWeil.Money.payLeft _ _ _ q40 _ (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q24 q30 q23
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q21 q23
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q23)))
   let q50 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q9 + q13
   let q51 := q6 + q50
   let q52 := q44 + q51
   have q53 := HeckeWeil.Money.payLeaf 0 348789426093961925049958972617562416742399999999999999999999999999999999999999999999999999999999996891728150421048908724785619621330766958428160 q16
   have q54 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q53
   have q55 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q54
   let q56 := HeckeWeil.Money.scale 0 q23
   let q57 := q21 + q56 + q30
   let q58 := q57 + q40
   have q59 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q55)
   let q60 := HeckeWeil.Money.scale 348789426093961925049958972617562416742399999999999999999999999999999999999999999999999999999999996891728150421048908724785619621330766958428160 q16
   let q61 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q60 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q51 + q58
   have q62 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 41 (q52 + q58) q61 q16 q59
   have q63 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q7 41)
   have q64 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q52 _ q49) q62 q63
   have q65 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q66 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q60 _ q65)
   have q67 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q51 _ q66)
   let q68 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q60
   let q69 := q68 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q70 := q69 + q51
   let q71 := q70 + q58
   have q72 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q71 q61 1 q67
   have q73 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q74 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q73
   have q75 := HeckeWeil.Money.payLeft _ _ _ q51 _ (HeckeWeil.Money.payRight _ _ _ q68 _ q74)
   have q76 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q71 (q68 + (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q51 + q58) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q58 _ q75)
   have q77 := HeckeWeil.Money.payLe _ _ _ _ _ _ q72 q76 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q78 := HeckeWeil.Money.payRight _ _ _ q33 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q38 _ q35 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q37 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q79 := HeckeWeil.Money.payRight _ _ _ q70 _ (HeckeWeil.Money.payRight _ _ _ q57 _ q78)
   have q80 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q75) q79 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
   have q81 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q48 q64) (HeckeWeil.Money.stepLL _ _ _ q77 q80)
   have q82 := HeckeWeil.Money.payRight _ _ _ q69 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q6 _ q50 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q5 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   let q83 := q35 + (q37 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q84 := q57 + (q33 + q83)
   have q85 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ q84 _ q82) (HeckeWeil.Money.flipEq _ _ Real.log_one)
   have q86 := HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 q4
   have q87 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)) _ q86
   have q88 := HeckeWeil.Money.payRight _ _ _ q69 _ (HeckeWeil.Money.payLeft _ _ _ q50 _ q87)
   have q89 := HeckeWeil.Money.payRight _ _ _ q57 _ (@HeckeWeil.Money.payLeft 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 q33 _ q83 q31
     (@HeckeWeil.Money.payLeft 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 q32 _ _ q31
     (@HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 q31)))
   let q90 := HeckeWeil.Money.scale 0 q4
   let q91 := q90 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)
   let q92 := q69 + (q91 + q50)
   have q93 := HeckeWeil.Money.NormLemma.ticomm q3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q94 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q95 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q93 q94)
   have q96 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q88) (HeckeWeil.Money.payRight _ _ _ q92 _ q89) q95
   have q97 := HeckeWeil.Money.payRight _ _ _ q91 _ (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q10 _ q13 q9
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q9))
   let q98 := HeckeWeil.Money.scale 0 q20
   let q99 := HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394351734 q31
   let q100 := q99 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q101 := q100 + q83
   let q102 := q98 + q56 + q30 + q101
   have q103 := HeckeWeil.Money.payLeft _ _ _ q102 _ (HeckeWeil.Money.payRight _ _ _ q69 _ q97)
   have q104 := HeckeWeil.Money.payLeft _ _ _ q101 _ (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q30 q20
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q98 q21 q56 q20
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q20)))
   have q105 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q103 (HeckeWeil.Money.payRight _ _ _ q92 _ q104)
   have q106 := HeckeWeil.Money.payRight _ _ _ q69 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q14 _ q91 q12
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q13 _ q10 q12
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q12)))
   have q107 := HeckeWeil.Money.DB.rpPos _ q3 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q108 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q3 q3
     (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q3)))
   have q109 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q108
   have q110 := HeckeWeil.Money.Translate.yes _ _ q109 (Param.r_eq u.base)
   have q111 := HeckeWeil.Money.stepTL _ _ _ q107 (HeckeWeil.Money.flipEq _ _ q110)
   have q112 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q7 25) q111
   have q113 := HeckeWeil.Money.DB.mulPP _ _ q112 (scale_pos c.q)
   have q114 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q113)
   have q115 := HeckeWeil.Money.payLe _ _ _ _ _ _ q105 (HeckeWeil.Money.payLeft _ _ _ q102 _ q106) q114
   have q116 := HeckeWeil.Money.payRight _ _ _ (q98 + q56) _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q27 q29 q26
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q26))
   let q117 := q10 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q12
   let q118 := q91 + q117
   let q119 := q69 + q118
   have q120 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q101 _ q116)
   let q121 := HeckeWeil.Money.scale 0 q26
   have q122 := HeckeWeil.Money.payLeft _ _ _ (q121 + q29) _
     (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q56 _ q98 q23
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q23))
   have q123 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q101 _ q122)
   have q124 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q20
   have q125 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q23) _ q124
   have q126 := HeckeWeil.Money.payLeft _ _ _ (q121 + q29) _ q125
   have q127 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q101 _ q126)
   have q128 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q7 20) q111
   have q129 := HeckeWeil.Money.DB.mulPP _ _ q128 (scale_pos c.q)
   have q130 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q129)
   have q131 := HeckeWeil.Money.payLe _ _ _ _ _ _ q120 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q123 q127) q130
   have q132 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q85 q96) (HeckeWeil.Money.stepLL _ _ _ q115 q131)
   let q133 := q24 + (q121 + q29)
   have q134 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q135 := HeckeWeil.Money.payLeft _ _ _ (q35 + (HeckeWeil.Money.scale 0 q36 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ (HeckeWeil.Money.payRight _ _ _ q99 _ q134)
   have q136 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q135)
   have q137 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q36
   have q138 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q137
   have q139 := HeckeWeil.Money.payRight _ _ _ q100 _ (HeckeWeil.Money.payRight _ _ _ q35 _ q138)
   have q140 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q139)
   let q141 := q99 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q142 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q34
   have q143 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q36 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q142
   have q144 := HeckeWeil.Money.payRight _ _ _ q133 _ (HeckeWeil.Money.payRight _ _ _ q141 _ q143)
   have q153 := fun (q145 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q146 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q148 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q145 :); have q149 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q146 :); have q152 := (fun (q147 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q150 := (HeckeWeil.Money.stepTL _ _ _ q149 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q147) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q148 q150) :) :);
     (HeckeWeil.Money.refuteLe _ _ q152 :)
   have q154 := HeckeWeil.Money.protectCut _ q153 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q155 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q156 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q157 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q156
   have q158 := HeckeWeil.Money.NormLemma.tr _ _ _ q157 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q159 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q158
   have q160 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q159) (HeckeWeil.Money.NormLemma.rr q3)
   have q161 := HeckeWeil.Money.Translate.yes _ _ q160 (Param.t_big u.base)
   have q162 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q161
   have q163 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q154 q162)
   have q164 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q136 q140) (HeckeWeil.Money.payRight _ _ _ q119 _ q144) (HeckeWeil.Money.flipEq _ _ q163)
   have q165 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q166 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q165
   have q167 := HeckeWeil.Money.payLeft _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q68 _ q166)
   let q168 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q34
   let q169 := q133 + (q141 + (q168 + (HeckeWeil.Money.scale 0 q36 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
   let q170 := q68 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q118 + q169
   have q171 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q170 (q119 + q169) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q169 _ q167)
   have q172 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
   have q173 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payLeft _ _ _ q60 _ q172)
   have q174 := HeckeWeil.Money.payLeft _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q118 _ q173)
   let q175 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q60 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q118
   have q176 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q170 (q175 + q169) 1 q174
   have q177 := HeckeWeil.Money.payLt _ _ _ _ _ _ q171 q176 HeckeWeil.Money.LogConst.upper
   have q178 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q36) _ q178
   have q180 := HeckeWeil.Money.payRight _ _ _ q141 _ (HeckeWeil.Money.payRight _ _ _ q168 _ q179)
   have q181 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q180)
   have q182 := HeckeWeil.Money.payRight _ _ _ q133 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q141 q36 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q38 q168 q36
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q37 _ q36 q137)))
   have q183 := HeckeWeil.Money.payLe _ _ _ _ _ _ q181 (HeckeWeil.Money.payRight _ _ _ q175 _ q182) (@HeckeWeil.Money.DB.logPosLe _ q3 (@Real.exp_pos _) q161)
   have q184 := HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 q31
   have q185 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q184
   have q186 := HeckeWeil.Money.payLeft _ _ _ (q168 + q38) _ q185
   have q187 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q186)
   have q188 := HeckeWeil.Money.payLeaf 348789426093961925049958972617562416742399999999999999999999999999999999999999999999999999999999996891728150421048908724785619621330766958428160 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 q16
   have q189 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1) _ q188
   have q190 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q189
   let q191 := q32 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q192 := q133 + (q191 + (q168 + q38))
   have q193 := HeckeWeil.Money.payLeft _ _ _ q192 _ (HeckeWeil.Money.payLeft _ _ _ q118 _ q190)
   have q194 := HeckeWeil.Money.DB.logPosLe _ _ q107 (HeckeWeil.Money.flipEq _ _ q110)
   have q195 := HeckeWeil.Money.stepLL _ _ _ q183 (HeckeWeil.Money.payLe _ _ _ _ _ _ q187 q193 q194)
   have q196 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q164 q177) q195
   let q197 := HeckeWeil.Money.scale 433860017824196540915802624475504469606399999999999999999999999999999999999999999999999999999999996133613065157890105974733331724094368655604027 q16
   let q198 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q197
   let q199 := q198 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q200 := HeckeWeil.Money.payZero 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 (q199 + q118 + q192)
   have q201 := HeckeWeil.Money.payLeft _ _ _ q192 _ (@HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 q118 _ q199 q4
     (@HeckeWeil.Money.payLeft 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697175867 q91 _ q117 q4 q87))
   have q202 := HeckeWeil.Money.payLt _ _ _ _ _ _ q200 q201 (HeckeWeil.Money.DB.mulPP _ _ q154 q162)
   let q203 := q5 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)
   let q204 := q199 + (q203 + q117)
   have q205 := HeckeWeil.Money.payRight _ _ _ q204 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q133 q34 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q39 _ q191 q34
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q35 q168 q38 q34 q142)))
   let q206 := q191 + q39
   have q207 := HeckeWeil.Money.payLeft _ _ _ q206 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q24 q28 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q29 _ q121 q28
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q28)))
   have q211 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q31) _ (HeckeWeil.Money.payLeaf 0 1 q4)
   have q212 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q16) _ q211
   have q213 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q16) _ (@HeckeWeil.Money.payRight 1 _ _ q90 q31 (@HeckeWeil.Money.payLeaf 1 1 q31))
   have q218 := fun (q208 : q31 = q4) (q209 : q31 ≤ q16) => have q214 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q212 q213 (HeckeWeil.Money.flipEq _ _ q208) :); have q217 := (fun (q210 : q16 < q4) => have q215 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q31 q16 q213 (@HeckeWeil.Money.payLeft 1 _ _ _ q16 (@HeckeWeil.Money.payLeaf 1 1 q16)) q209) (@HeckeWeil.Money.payLt 0 _ _ _ q16 q4 (@HeckeWeil.Money.payLeft 1 _ _ _ q16
     (@HeckeWeil.Money.payLeaf 1 1 q16)) q212 q210) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q214 q215) :) :); (HeckeWeil.Money.refuteLt _ _ q217 :)
   have q219 := HeckeWeil.Money.protectCut _ q218 (HeckeWeil.Money.DB.rpLog _ _ _ q93 q94) q194
   have q220 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q4) _ _ _ (HeckeWeil.Money.Bridge.right q16) (HeckeWeil.Money.DB.mulPP _ _ q154 q162) q219
   have q221 := HeckeWeil.Money.payLe _ _ _ _ _ _ q205 (HeckeWeil.Money.payRight _ _ _ q204 _ q207) q220
   have q222 := HeckeWeil.Money.payRight _ _ _ q203 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q13 _ q10 q12
     (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q12))
   let q223 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q28
   let q224 := q24 + (q121 + q223) + q206
   have q225 := HeckeWeil.Money.payLeft _ _ _ q224 _ (HeckeWeil.Money.payRight _ _ _ q199 _ q222)
   let q226 := q203 + q14
   have q227 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q228 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q227
   have q229 := HeckeWeil.Money.payLeft _ _ _ q226 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q228)
   let q230 := q198 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q231 := q230 + q226
   have q232 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1 (q199 + q226 + q224) (q231 + q224) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q224 _ q229)
   have q233 := HeckeWeil.Money.payLeft _ _ _ q206 _ (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q24 q26
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q121 q27 q223 q26
     (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q26)))
   have q234 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q232 (HeckeWeil.Money.payRight _ _ _ q231 _ q233)
   let q236 := HeckeWeil.Money.NormLemma.qp 399999999999999999999 0 * ((ParamV.P u)⁻¹ * q2)
   let q237 := q25 + q236
   let q240 := HeckeWeil.Money.scale 2 q236
   let q242 := HeckeWeil.Money.scale 2 q25
   have q243 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q237 + HeckeWeil.Money.scale 2 q11) _ (@HeckeWeil.Money.payLeft 2 q242 _ q240 q25 (@HeckeWeil.Money.payLeaf 2 2 q25))
   let q244 := HeckeWeil.Money.scale 4 q25
   have q245 := HeckeWeil.Money.payRight _ _ _ q244 _ (HeckeWeil.Money.payLeaf 2 2 q236)
   have q246 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q237 + HeckeWeil.Money.scale 2 q11) _ q245
   have q248 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q237) _ (HeckeWeil.Money.payLeaf 0 2 q11)
   have q249 := HeckeWeil.Money.payRight _ _ _ (q244 + HeckeWeil.Money.scale 4 q236) _ q248
   have q250 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q11) _ (HeckeWeil.Money.payLeaf 0 2 q237)
   have q251 := HeckeWeil.Money.payRight _ _ _ (q244 + HeckeWeil.Money.scale 4 q236) _ q250
   let q253 := q244 + q240
   let q254 := HeckeWeil.Money.scale 2 q237
   let q255 := q254 + HeckeWeil.Money.scale 0 q11
   have q256 := HeckeWeil.Money.payScale 1 2 (q253 + q255) (q244 + HeckeWeil.Money.scale 4 q236 + q255) q236 (@HeckeWeil.Money.payLeft 2 _ _ _ q236 q245)
   have q257 := HeckeWeil.Money.payRight _ _ _ q253 _ (@HeckeWeil.Money.payRight 1 _ _ q254 q11 (@HeckeWeil.Money.payLeaf 0 1 q11))
   let q258 := q254 + HeckeWeil.Money.scale 1 q11
   have q259 := HeckeWeil.Money.payScale 1 2 (q242 + q240 + q258) (q253 + q258) q25 (@HeckeWeil.Money.payLeft 2 _ q253 _ q25 (@HeckeWeil.Money.payLeft 2 q242 q244 q240 q25 (@HeckeWeil.Money.payLeaf 2 2 q25)))
   have q264 := fun (q235 : q237 = q237) (q238 : q11 < q237) (q239 : q240 ≤ q11) => have q247 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q237 (@HeckeWeil.Money.payLeft 2 _ _ _ q237
     (@HeckeWeil.Money.payLeaf 0 2 q237))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q243 q246) (HeckeWeil.Money.weakenEq _ _ q235) :); have q252 := (HeckeWeil.Money.stepLT _ _ _ q247 (HeckeWeil.Money.payLt _ _ _ _ _ _ q249 q251 q238) :);
     have q263 := (fun (q241 : q242 ≤ q11) => have q260 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q259 (@HeckeWeil.Money.payRight 1 q258 _ _ q11 (@HeckeWeil.Money.payRight 1 _ _ q254 q11 (@HeckeWeil.Money.payLeaf 1 1 q11))) q241 :);
     have q261 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q256 q257 q239) q260 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTL _ _ _ q252 q261) :) :); (HeckeWeil.Money.refuteLe _ _ q263 :)
   have q265 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 41)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 41) (@HeckeWeil.Money.NormLemma.tr _ _ q22 (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _
     (HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.qp_nat 40)) (@HeckeWeil.Money.NormLemma.rpnat q7 40))
   have q266 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q265
   have q267 := HeckeWeil.Money.NormLemma.tr _ _ _ q266 (HeckeWeil.Money.NormLemma.ticomm q2 q22)
   have q268 := HeckeWeil.Money.Translate.rsub (2 * C0) (-(2 * C0))
   have q269 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 19)
   have q270 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 19
   have q271 := HeckeWeil.Money.NormLemma.qp_pow 9 0 20 99999999999999999999 0 rfl
   have q272 := HeckeWeil.Money.NormLemma.tr _ _ _ q269 (HeckeWeil.Money.NormLemma.tr _ _ _ q270 q271)
   have q273 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 20) q272
   have q274 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q273
   have q275 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 99999999999999999999 0)
   have q276 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 20) (HeckeWeil.Money.NormLemma.tr _ _ _ q274 q275)
   have q277 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q276
   have q278 := HeckeWeil.Money.NormLemma.qp_mul 1 0 99999999999999999999 0 199999999999999999999 0 rfl
   have q279 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q277 q278) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co _ _ _ (@HeckeWeil.Money.NormLemma.co _ _ _
     (HeckeWeil.Money.NormLemma.tr _ _ _ q277 q278))) (@HeckeWeil.Money.NormLemma.nene _))
   have q280 := HeckeWeil.Money.NormLemma.qp_add 199999999999999999999 0 199999999999999999999 0 399999999999999999999 0 rfl
   have q281 := HeckeWeil.Money.NormLemma.tr _ (2 * OfScientific.ofScientific 1 false 20 + - -(2 * OfScientific.ofScientific 1 false 20)) _ q268 (HeckeWeil.Money.NormLemma.tr _ _ _ q279 q280)
   have q282 := HeckeWeil.Money.NormLemma.ticomm q2 ((ParamV.P u)⁻¹)
   have q283 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv q2 (ParamV.P u)) q282
   have q284 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q281 q283
   have q285 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q267 q284
   have q286 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 51)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 51) (@HeckeWeil.Money.NormLemma.tr _ _ q8 (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _
     (HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.qp_nat 50)) (@HeckeWeil.Money.NormLemma.rpnat q7 50))
   have q287 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) q286
   have q288 := HeckeWeil.Money.NormLemma.tr _ _ _ q287 (HeckeWeil.Money.NormLemma.ticomm q2 q8)
   let q291 := Real.log q236
   let q292 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q291
   have q297 := fun (q290 : q292 ≤ q12) (q293 : 0 < q11) => have q296 := (fun (q294 : q11 < q240) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q11 q12 (HeckeWeil.Money.Bridge.right q11) _ q240 q292
     (@HeckeWeil.Money.Bridge.dyadic _ q236 q291 (@HeckeWeil.Money.Bridge.right q236) 1) q293 q294) q290 :); (HeckeWeil.Money.refuteLt _ _ q296 :)
   let q299 := HeckeWeil.Money.scale 51 q16
   let q300 := Real.log (ParamV.P u)⁻¹
   let q301 := Real.log (ParamV.P u)
   let q302 := Real.log (q7 ^ 100)
   let q303 := HeckeWeil.Money.scale 100 q16
   let q304 := q9 + q20
   let q305 := Real.log ((ParamV.P u)⁻¹ * q2)
   let q306 := q300 + q20
   let q307 := Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0) + q305
   let q309 := q28 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q333 := HeckeWeil.Money.scale 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q4
   let q334 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q9
   let q335 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q12
   let q336 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q20
   let q337 := q336 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q300
   let q338 := q335 + q337
   let q339 := q333 + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log 1) + q334) + q338
   let q340 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q301
   let q341 := q340 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 604911456616179283037254455266268555300044800000000000000000000000000000000000000000000000000000000060491145661617928303725445526626855530004480000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q342 := HeckeWeil.Money.payLeaf 871122859317602466466238995025326621327359999999999999999999999999999999999999999999999999999999992236901526905253859839464571932299281379098624000 444272658251977257897781887462916576876953599999999999999999999999999999999999999999999999999999996040819778721679468518126931685472633503340298240 q16
   have q343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000041932462172633547900142478839057736253399105536 1) _ q342
   have q344 := HeckeWeil.Money.payLeft _ _ _ q339 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q343)
   let q345 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q305
   let q346 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q291
   let q347 := q345 + (q346 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0)))
   let q348 := HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 q28
   let q349 := HeckeWeil.Money.scale 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q31
   let q350 := q349 + HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q351 := q348 + q350
   let q352 := q347 + q351
   let q353 := HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 q34
   let q354 := HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 q36
   let q355 := q354 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q302
   let q356 := q353 + q355 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0))))
   let q357 := q352 + q356
   let q358 := HeckeWeil.Money.scale 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000041932462172633547900142478839057736253399105536 1 + HeckeWeil.Money.scale 871122859317602466466238995025326621327359999999999999999999999999999999999999999999999999999999992236901526905253859839464571932299281379098624000 q16
   let q359 := q358 + q341
   have q360 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 51 (q359 + q339 + q357)
     (HeckeWeil.Money.scale 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000041932462172633547900142478839057736253399105536 1 + HeckeWeil.Money.scale 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882438922240 q16 + q341 + q339 + q357) q16
     (HeckeWeil.Money.payLeft _ _ _ q357 _ q344)
   have q361 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q9
   have q362 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log 1)) _ q361
   have q363 := HeckeWeil.Money.payLeft _ _ _ q338 _ (HeckeWeil.Money.payRight _ _ _ q333 _ q362)
   have q364 := HeckeWeil.Money.payLeft _ _ _ q357 _ (HeckeWeil.Money.payRight _ _ _ q359 _ q363)
   let q366 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999844738030538105077196789291438645985627581972480 q9
   let q367 := q333 + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log 1) + q366)
   have q368 := HeckeWeil.Money.payRight _ _ _ q367 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 _ q337 q335 q300
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 _ _ q336 q300
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q300)))
   have q369 := HeckeWeil.Money.payLeft _ _ _ q357 _ (HeckeWeil.Money.payRight _ _ _ q359 _ q368)
   let q370 := HeckeWeil.Money.scale 0 q300
   let q371 := q335 + (q336 + q370)
   let q372 := q367 + q371
   have q373 := HeckeWeil.Money.payLeft _ _ _ q372 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 _ q341 q358 q301
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 _ q340 _ q301
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q301)))
   have q374 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q357 _ q373)
   let q376 := HeckeWeil.Money.scale 0 q301
   let q377 := q376 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 604911456616179283037254455266268555300044800000000000000000000000000000000000000000000000000000000060491145661617928303725445526626855530004480000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q378 := HeckeWeil.Money.payLeaf 0 871122859317602466466238995025326621327359999999999999999999999999999999999999999999999999999999992236901526905253859839464571932299281379098624000 q16
   have q379 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000041932462172633547900142478839057736253399105536 1) _ q378
   have q380 := HeckeWeil.Money.payLeft _ _ _ q372 _ (HeckeWeil.Money.payLeft _ _ _ q377 _ q379)
   let q381 := HeckeWeil.Money.scale 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000041932462172633547900142478839057736253399105536 1 + q43 + q377 + q372
   have q382 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 100 (q381 + q357) (q358 + q377 + q372 + q357) q16
     (HeckeWeil.Money.payLeft _ _ _ q357 _ q380)
   have q383 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0)))) _ (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q355 _ q353 q302
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 _ _ q354 q302
     (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q302)))
   have q384 := HeckeWeil.Money.payRight _ _ _ q381 _ (HeckeWeil.Money.payRight _ _ _ q352 _ q383)
   have q386 := HeckeWeil.Money.payLeaf 41932462172633547900142478839057736253399105536 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q387 := HeckeWeil.Money.payLeft _ _ _ q377 _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q386)
   let q388 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999844738030538105077196789291438645985627581972480 q302
   let q389 := q354 + q388
   let q390 := q353 + q389
   let q391 := q352 + (q390 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0)))))
   have q392 := HeckeWeil.Money.payLeft _ _ _ q391 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q387)
   let q393 := HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 1 + q43
   let q394 := q393 + q377
   let q395 := q394 + q372
   let q396 := q395 + q391
   have q397 := HeckeWeil.Money.payScale 41932462172633547900142478839057736253399105536 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q396 (q381 + q391) 1 q392
   have q398 := HeckeWeil.Money.payLeaf 41932462172633547900142478839057736253399105536 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q399 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 604911456616179283037254455266268555300044800000000000000000000000000000000000000000000000000000000060491145661617928303725445526626855530004480000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q398
   have q400 := HeckeWeil.Money.payRight _ _ _ q393 _ (HeckeWeil.Money.payRight _ _ _ q376 _ q399)
   have q401 := HeckeWeil.Money.payLeft _ _ _ q391 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q400)
   have q402 := HeckeWeil.Money.payScale 41932462172633547900142478839057736253399105536 1 q396 (q393 + (q376 + (HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 604911456616179283037254455266268555300044800000000000000000000000000000000000000000000000000000000060491145661617928303725445526626855530004480000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q372 + q391) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q401
   have q404 := HeckeWeil.Money.payLeaf 41932462172633547900142478839057736253399105536 41932462172633547900142478839057736253399105536 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q405 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0))) _ q404
   have q406 := HeckeWeil.Money.payRight _ _ _ q352 _ (HeckeWeil.Money.payRight _ _ _ q390 _ q405)
   have q410 := HeckeWeil.Money.payLeaf 41932462172633547900142478839057736253399105536 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999880436553096418990698252166880265256560391880704
     (Real.log 1)
   have q411 := HeckeWeil.Money.payRight _ _ _ q333 _ (HeckeWeil.Money.payLeft _ _ _ q366 _ q410)
   have q412 := HeckeWeil.Money.payRight _ _ _ q394 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q411)
   let q413 := q390 + (HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0))))
   have q414 := HeckeWeil.Money.payLeft _ _ _ (q352 + q413) _ q412
   have q416 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0))
   have q417 := HeckeWeil.Money.payRight _ _ _ q345 _ (HeckeWeil.Money.payRight _ _ _ q346 _ q416)
   have q418 := HeckeWeil.Money.payLeft _ _ _ q413 _ (HeckeWeil.Money.payLeft _ _ _ q351 _ q417)
   let q419 := q333 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 (Real.log 1) + q366) + q371
   let q420 := q394 + q419
   have q421 := HeckeWeil.Money.payLeaf 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q422 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0))) _ q421
   have q423 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q422
   let q424 := q346 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0))
   let q425 := q345 + q424
   let q426 := q425 + q351
   have q427 := HeckeWeil.Money.payRight _ _ _ q426 _ (HeckeWeil.Money.payRight _ _ _ q390 _ q423)
   let q428 := q390 + (HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998447380305381050771967892914386459856275819724800
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0))))
   let q429 := q426 + q428
   let q430 := q420 + q429
   have q431 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 10 (q420 + (q426 + q413)) q430 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q420 _ q427)
   have q432 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240
     (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))
   have q433 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998447380305381050771967892914386459856275819724800 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))) _ q432
   have q434 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q433
   have q435 := HeckeWeil.Money.payRight _ _ _ q426 _ (HeckeWeil.Money.payRight _ _ _ q390 _ q434)
   have q436 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q431 (HeckeWeil.Money.payRight _ _ _ q420 _ q435)
   have q438 := HeckeWeil.Money.payLeaf 604911456616179283037254455266268555300044800000000000000000000000000000000000000000000000000000000060491145661617928303725445526626855530004480000 191647029049872542622572578905571856692019199999999999999999999999999999999999999999999999999999998292118335919155849164682205825105841903401697280
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q439 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q438
   have q440 := HeckeWeil.Money.payRight _ _ _ q393 _ (HeckeWeil.Money.payRight _ _ _ q376 _ q439)
   have q441 := HeckeWeil.Money.payLeft _ _ _ q429 _ (HeckeWeil.Money.payLeft _ _ _ q419 _ q440)
   let q442 := q393 + (q376 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 796558485666051825659827034171840411992063999999999999999999999999999999999999999999999999999999998352609481580773777468407651351732697433406177280
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q443 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 22 q430 (q442 + q419 + q429) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q441
   have q444 := HeckeWeil.Money.payLeaf 41932462172633547900142478839057736253399105536 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240
     (Real.log 1)
   have q445 := HeckeWeil.Money.payRight _ _ _ q333 _ (HeckeWeil.Money.payLeft _ _ _ q366 _ q444)
   have q446 := HeckeWeil.Money.payRight _ _ _ q442 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q445)
   have q447 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q443 (HeckeWeil.Money.payLeft _ _ _ q429 _ q446)
   have q450 := HeckeWeil.Money.payLeaf 0 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q4
   have q451 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999964301477441686086498537124558380729067190091776
     (Real.log 1) + q366) _ q450
   have q452 := HeckeWeil.Money.payRight _ _ _ q442 _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q451)
   have q453 := HeckeWeil.Money.payRight _ _ _ q425 _
     (@HeckeWeil.Money.payRight 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q350 _ q348 q31
     (@HeckeWeil.Money.payLeft 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q349 _ _ q31
     (@HeckeWeil.Money.payLeaf 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q31)))
   let q454 := q90 + (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999964301477441686086498537124558380729067190091776 (Real.log 1) + q366)
   have q455 := HeckeWeil.Money.payRight _ _ _ (q442 + (q454 + q371)) _ (HeckeWeil.Money.payLeft _ _ _ q428 _ q453)
   let q457 := q98 + q370
   have q458 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999964301477441686086498537124558380729067190091776 (Real.log 1)) _ q361
   have q459 := HeckeWeil.Money.payLeft _ _ _ (q335 + q457) _ (HeckeWeil.Money.payRight _ _ _ q90 _ q458)
   let q460 := HeckeWeil.Money.scale 2630791035139159448728041764976486396408627199999999999999999999999999999999999999999999999999999976555442611253866656715183007235543829764631387618 q31
   let q461 := q348 + (q460 + HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q462 := q425 + q461 + q428
   have q463 := HeckeWeil.Money.payLeft _ _ _ q462 _ (HeckeWeil.Money.payRight _ _ _ q442 _ q459)
   have q464 := HeckeWeil.Money.payRight _ _ _ q454 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q457 _ q335 q20
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q98 q336 q370 q20
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q20)))
   have q465 := HeckeWeil.Money.payLeft _ _ _ q462 _ (HeckeWeil.Money.payRight _ _ _ q442 _ q464)
   let q466 := HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999964301477441686086498537124558380729067190091776 (Real.log 1) + q334
   let q467 := q90 + q466
   have q468 := HeckeWeil.Money.payRight _ _ _ q467 _
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q335 _ q457 q12
     (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q12))
   have q469 := HeckeWeil.Money.payLeft _ _ _ q462 _ (HeckeWeil.Money.payRight _ _ _ q442 _ q468)
   have q471 := HeckeWeil.Money.payLeft _ _ _ q428 _
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 _ q425 q461 q305
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 _ q345 q424 q305
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q305)))
   let q472 := HeckeWeil.Money.scale 17422457186352049329324779900506532426547199999999999999999999999999999999999999999999999999999999844738030538105077196789291438645985627581972480 q12
   have q473 := HeckeWeil.Money.payRight _ _ _ (q442 + (q467 + (q472 + q457))) _ q471
   have q474 := HeckeWeil.Money.payRight _ _ _ q467 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q457 _ q472 q300
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q370 _ q98 q300
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q300)))
   let q475 := HeckeWeil.Money.scale 0 q305
   let q476 := q475 + q424 + q461 + q428
   have q477 := HeckeWeil.Money.payLeft _ _ _ q476 _ (HeckeWeil.Money.payRight _ _ _ q442 _ q474)
   have q478 := HeckeWeil.Money.payRight _ _ _ q467 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 _ q337 q472 q20
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q98 q336 _ q20
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q20)))
   have q479 := HeckeWeil.Money.payLeft _ _ _ q476 _ (HeckeWeil.Money.payRight _ _ _ q442 _ q478)
   have q483 := HeckeWeil.Money.payLeft _ _ _ q461 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 _ q424 q475 q291
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 _ q346 _ q291
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q291)))
   let q484 := q472 + q337
   let q485 := q467 + q484
   let q486 := q442 + q485
   have q487 := HeckeWeil.Money.payRight _ _ _ q486 _ (HeckeWeil.Money.payLeft _ _ _ q428 _ q483)
   let q488 := HeckeWeil.Money.scale 0 q291
   have q489 := HeckeWeil.Money.payRight _ _ _ q475 _ (HeckeWeil.Money.payRight _ _ _ q488 _ q416)
   have q490 := HeckeWeil.Money.payLeft _ _ _ q428 _ (HeckeWeil.Money.payLeft _ _ _ q461 _ q489)
   have q491 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q305
   have q492 := HeckeWeil.Money.payLeft _ _ _ (q488 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0))) _ q491
   have q493 := HeckeWeil.Money.payLeft _ _ _ q428 _ (HeckeWeil.Money.payLeft _ _ _ q461 _ q492)
   have q494 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q486 _ q490) (HeckeWeil.Money.payRight _ _ _ q486 _ q493)
   let q496 := q345 + (q488 + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0)))
   have q497 := HeckeWeil.Money.payLeaf 0 41932462172633547900142478839057736253399105536 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q498 := HeckeWeil.Money.payRight _ _ _ q348 _ (HeckeWeil.Money.payRight _ _ _ q460 _ q497)
   let q499 := HeckeWeil.Money.scale 0 q36 + q388
   have q500 := HeckeWeil.Money.payLeft _ _ _ (q353 + q499 + (HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998447380305381050771967892914386459856275819724800
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0))))) _ (HeckeWeil.Money.payRight _ _ _ q496 _ q498)
   have q501 := HeckeWeil.Money.payLeaf 0 41932462172633547900142478839057736253399105536 q36
   have q502 := HeckeWeil.Money.payRight _ _ _ q353 _ (HeckeWeil.Money.payLeft _ _ _ q388 _ q501)
   have q503 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998447380305381050771967892914386459856275819724800
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0)))) _ q502
   have q504 := HeckeWeil.Money.payRight _ _ _ (q496 + q461) _ q503
   have q505 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q486 _ q500) (HeckeWeil.Money.payRight _ _ _ q486 _ q504)
   let q506 := q496 + (q348 + (q460 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))))
   have q507 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998447380305381050771967892914386459856275819724800
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0)))) _ (@HeckeWeil.Money.payLeft 41932462172633547900142478839057736253399105536 q353 _ q499 q34
     (@HeckeWeil.Money.payLeaf 41932462172633547900142478839057736253399105536 41932462172633547900142478839057736253399105536 q34))
   have q508 := HeckeWeil.Money.payRight _ _ _ q486 _ (HeckeWeil.Money.payRight _ _ _ q506 _ q507)
   have q510 := HeckeWeil.Money.payLeaf 191647029049872542622572578905571856692019199999999999999999999999999999999999999999999999999999998292118335919155849164682205825105841903401697280 604911456616179283037254455266268555300044800000000000000000000000000000000000000000000000000000000060491145661617928303725445526626855530004480000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q511 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q510
   have q512 := HeckeWeil.Money.payRight _ _ _ q393 _ (HeckeWeil.Money.payRight _ _ _ q376 _ q511)
   let q513 := HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072 q34
   let q514 := q513 + q499
   let q515 := q506 + (q514 + (HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 174224571863520493293247799005065324265471999999999999999999999999999999999999999999999999999999998447380305381050771967892914386459856275819724800
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0)))))
   have q516 := HeckeWeil.Money.payLeft _ _ _ q515 _ (HeckeWeil.Money.payLeft _ _ _ q485 _ q512)
   let q517 := q376 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 191647029049872542622572578905571856692019199999999999999999999999999999999999999999999999999999998292118335919155849164682205825105841903401697280
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q518 := q393 + q517 + q485 + q515
   have q519 := HeckeWeil.Money.payScale 60491145661617928303725445526626855530004480000000000000000000000000000000000000000000000000000000006049114566161792830372544552662685553000448 10000 q518 (q486 + q515) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q516
   have q520 := HeckeWeil.Money.payLeft _ _ _ q485 _ (@HeckeWeil.Money.payLeft 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000041932462172633547900142478839057736253399105536 q393 _ q517 _
     (@HeckeWeil.Money.payLeft 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000041932462172633547900142478839057736253399105536 _ _ q43 _
     (@HeckeWeil.Money.payLeaf 41932462172633547900142478839057736253399105536 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000041932462172633547900142478839057736253399105536 _)))
   let q521 := HeckeWeil.Money.scale 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000083864924345267095800284957678115472506798211072 1 + q43
   let q522 := q521 + q517 + q485
   let q523 := q522 + q515
   have q524 := HeckeWeil.Money.payScale 60491145661617928303725445526626855530004480000000000000000000000000000000000000000000000000000000006049114566161792830372544552662685553000448 6932 q518 q523 1
     (HeckeWeil.Money.payLeft _ _ _ q515 _ q520)
   let q526 := q506 + (q514 + (HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0)))))
   let q527 := q522 + q526
   have q528 := HeckeWeil.Money.payScale 21267647932558653966460912964485513215999999999999999999999999999999999999999999999999999999999999810471228684210299312486928025690900424294400 4096 q527 q523 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400 _ q515 q522 _
     (@HeckeWeil.Money.payRight 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400 _ _ q506 _
     (@HeckeWeil.Money.payRight 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400 _ _ q514 _ q423)))
   have q529 := HeckeWeil.Money.payLeaf 191647029049872542622572578905571856692019199999999999999999999999999999999999999999999999999999998292118335919155849164682205825105841903401697280 404553198973130715750019486410443432394751999999999999999999999999999999999999999999999999999999996394783712031048313522126344904692307870928076800
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q530 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q529
   have q531 := HeckeWeil.Money.payRight _ _ _ q521 _ (HeckeWeil.Money.payRight _ _ _ q376 _ q530)
   have q532 := HeckeWeil.Money.payLeft _ _ _ q526 _ (HeckeWeil.Money.payLeft _ _ _ q485 _ q531)
   let q533 := q376 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 596200228023003258372592065316015289086771199999999999999999999999999999999999999999999999999999994686902047950204162686808550729798149774329774080
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q534 := q521 + q533 + q485
   have q535 := HeckeWeil.Money.payScale 21267647932558653966460912964485513215999999999999999999999999999999999999999999999999999999999999810471228684210299312486928025690900424294400 19022 q527 (q534 + q526) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q532
   have q536 := HeckeWeil.Money.payRight _ _ _ q513 _ (HeckeWeil.Money.payLeft _ _ _ q388 _ q501)
   have q537 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0)))) _ q536
   have q538 := HeckeWeil.Money.payRight _ _ _ q534 _ (HeckeWeil.Money.payRight _ _ _ q506 _ q537)
   have q540 := HeckeWeil.Money.payLeaf 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q31
   have q541 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q540
   have q542 := HeckeWeil.Money.payRight _ _ _ q496 _ (HeckeWeil.Money.payRight _ _ _ q348 _ q541)
   let q543 := q513 + q389 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0))))
   have q544 := HeckeWeil.Money.payRight _ _ _ q534 _ (HeckeWeil.Money.payLeft _ _ _ q543 _ q542)
   have q545 := HeckeWeil.Money.payLeft _ _ _ q485 _
     (@HeckeWeil.Money.payLeft 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q521 _ q533 q16
     (@HeckeWeil.Money.payRight 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q43 _ _ q16
     (@HeckeWeil.Money.payLeaf 0 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q16)))
   let q546 := q349 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q547 := q496 + (q348 + q546)
   have q548 := HeckeWeil.Money.payLeft _ _ _ (q547 + q543) _ q545
   have q552 := HeckeWeil.Money.payRight _ _ _ q513 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 _ q388 q354 q302
     (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q302))
   have q553 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0)))) _ q552
   let q554 := HeckeWeil.Money.scale 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q16
   let q555 := HeckeWeil.Money.scale 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000083864924345267095800284957678115472506798211072 1 + q554
   have q556 := HeckeWeil.Money.payRight _ _ _ (q555 + q533 + q485) _ (HeckeWeil.Money.payRight _ _ _ q547 _ q553)
   have q557 := HeckeWeil.Money.payLeft _ _ _ q485 _
     (@HeckeWeil.Money.payRight 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q533 _ q555 q301
     (@HeckeWeil.Money.payLeft 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q376 q340 _ q301
     (@HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q301)))
   let q558 := q547 + (q513 + q355 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0)))))
   let q560 := q555 + (q340 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 596200228023003258372592065316015289086771199999999999999999999999999999999999999999999999999999994686902047950204162686808550729798149774329774080
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q561 := HeckeWeil.Money.payRight _ _ _ q560 _
     (@HeckeWeil.Money.payLeft 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q467 _ q484 q4
     (@HeckeWeil.Money.payLeft 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 q90 q333 q466 q4 q450))
   have q563 := HeckeWeil.Money.payLeaf 41932462172633547900142478839057736253399105536 41932462172633547900142478839057736253399105536 q34
   have q564 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 87112285931760246646623899502532662132735999999999999999999999999999999999999999999999999999999999223690152690525385983946457193229928137909862400
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q355 _ q563)
   let q565 := q333 + q466
   let q566 := q560 + (q565 + q484)
   have q567 := HeckeWeil.Money.payRight _ _ _ q566 _ (HeckeWeil.Money.payRight _ _ _ q547 _ q564)
   have q568 := HeckeWeil.Money.payLeft _ _ _ q356 _ (@HeckeWeil.Money.payRight 41932462172633547900142478839057736253399105536 _ _ q496 q28 (@HeckeWeil.Money.payLeft 41932462172633547900142478839057736253399105536 q348 _ q546 q28
     (@HeckeWeil.Money.payLeaf 41932462172633547900142478839057736253399105536 41932462172633547900142478839057736253399105536 q28)))
   have q571 := HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q12
   have q572 := HeckeWeil.Money.payRight _ _ _ q565 _ (HeckeWeil.Money.payLeft _ _ _ q337 _ q571)
   let q573 := HeckeWeil.Money.scale 83864924345267095800284957678115472506798211072 q28
   let q574 := q573 + q546
   let q575 := q496 + q574 + q356
   have q576 := HeckeWeil.Money.payLeft _ _ _ q575 _ (HeckeWeil.Money.payRight _ _ _ q560 _ q572)
   have q577 := HeckeWeil.Money.payLeaf 596200228023003258372592065316015289086771199999999999999999999999999999999999999999999999999999994686902047950204162686808550729798149774329774080 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q578 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q577
   have q579 := HeckeWeil.Money.payRight _ _ _ q555 _ (HeckeWeil.Money.payRight _ _ _ q340 _ q578)
   let q580 := q565 + q338
   have q581 := HeckeWeil.Money.payLeft _ _ _ q575 _ (HeckeWeil.Money.payLeft _ _ _ q580 _ q579)
   let q582 := q555 + (q340 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 604911456616179283037254455266268555300044799999999999999999999999999999999999999999999999999999994609271063219256701285203196449121142588120760320
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q583 := q582 + q580
   have q584 := HeckeWeil.Money.payScale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 1 (q560 + q580 + q575) (q583 + q575) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q581
   have q585 := HeckeWeil.Money.payLeaf 0 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 q291
   have q586 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 (Real.log
     (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0))) _ q585
   have q587 := HeckeWeil.Money.payLeft _ _ _ q574 _ (HeckeWeil.Money.payRight _ _ _ q345 _ q586)
   have q588 := HeckeWeil.Money.payRight _ _ _ q583 _ (HeckeWeil.Money.payLeft _ _ _ q356 _ q587)
   have q590 := HeckeWeil.Money.payLeft _ _ _ q338 _ (@HeckeWeil.Money.payRight 41932462172633547900142478839057736253399105536 _ q466 q333 _ (@HeckeWeil.Money.payLeft 41932462172633547900142478839057736253399105536 _ _ q334 _
     (@HeckeWeil.Money.payLeaf 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999922369015269052538598394645719322992813790986240 41932462172633547900142478839057736253399105536 _)))
   let q591 := q347 + q574 + q356
   have q592 := HeckeWeil.Money.payLeft _ _ _ q591 _ (HeckeWeil.Money.payRight _ _ _ q582 _ q590)
   have q593 := HeckeWeil.Money.payLeaf 604911456616179283037254455266268555300044799999999999999999999999999999999999999999999999999999994609271063219256701285203196449121142588120760320 83864924345267095800284957678115472506798211072
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q594 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q593
   have q595 := HeckeWeil.Money.payRight _ _ _ q555 _ (HeckeWeil.Money.payRight _ _ _ q340 _ q594)
   have q596 := HeckeWeil.Money.payLeft _ _ _ q591 _ (HeckeWeil.Money.payLeft _ _ _ q339 _ q595)
   let q597 := q555 + (q340 + (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 604911456616179283037254455266268555300044799999999999999999999999999999999999999999999999999999994693135987564523797085488154127236615094918971392
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) + q339
   have q598 := HeckeWeil.Money.payScale 41932462172633547900142478839057736253399105536 2 (q582 + q339 + q591) (q597 + q591) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q596
   have q599 := HeckeWeil.Money.payLeft _ _ _ q356 _ (@HeckeWeil.Money.payRight 41932462172633547900142478839057736253399105536 q574 _ q347 _ (@HeckeWeil.Money.payRight 41932462172633547900142478839057736253399105536 q546 q350 q573 _
     (@HeckeWeil.Money.payRight 41932462172633547900142478839057736253399105536 _ _ q349 _ q497)))
   have q600 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q598 (HeckeWeil.Money.payRight _ _ _ q597 _ q599)
   have q601 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q604 := HeckeWeil.Money.payLeft _ _ _ q356 _ (@HeckeWeil.Money.payRight 41932462172633547900142478839057736253399105536 q351 _ q347 q28 (@HeckeWeil.Money.payLeft 41932462172633547900142478839057736253399105536 q348 q573 q350 q28
     (@HeckeWeil.Money.payLeaf 41932462172633547900142478839057736253399105536 41932462172633547900142478839057736253399105536 q28)))
   let q605 := HeckeWeil.Money.scale 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000041932462172633547900142478839057736253399105536 1 + q554 + q341 + q339
   have q606 := HeckeWeil.Money.payLeft _ _ _ q339 _ (@HeckeWeil.Money.payLeft 41932462172633547900142478839057736253399105536 _ q555 q341 _ (@HeckeWeil.Money.payLeft 41932462172633547900142478839057736253399105536 _ _ q554 _
     (@HeckeWeil.Money.payLeaf 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000041932462172633547900142478839057736253399105536 41932462172633547900142478839057736253399105536 _)))
   let q607 := q347 + (q573 + q350) + q356
   have q608 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q605 _ q604) (HeckeWeil.Money.payLeft _ _ _ q607 _ q606)
   have q609 := HeckeWeil.Money.payLeaf 604911456616179283037254455266268555300044799999999999999999999999999999999999999999999999999999994693135987564523797085488154127236615094918971392 5367355158097094131218237291399390240435085508608
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q610 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 41932462172633547900142478839057736253399105536
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q609
   have q611 := HeckeWeil.Money.payRight _ _ _ q555 _ (HeckeWeil.Money.payRight _ _ _ q340 _ q610)
   have q612 := HeckeWeil.Money.payLeft _ _ _ q607 _ (HeckeWeil.Money.payLeft _ _ _ q339 _ q611)
   let q613 := q597 + q607
   have q614 := HeckeWeil.Money.payScale 41932462172633547900142478839057736253399105536 128 q613 (q555 + q341 + q339 + q607) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q612
   have q615 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q608 (HeckeWeil.Money.payNeg _ _ _ _ q614)
   have q616 := HeckeWeil.Money.payScale 123228431 340282366920938463463374607431768211456 (q605 + q357) q613 q309 q615
   have q617 := HeckeWeil.Money.payLeaf 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 123228431 q16
   have q618 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419324621726335479001424788390577362533991055360000000000000000000000000000000000000000000000000000041932462172633547900142478839057736253399105536 1) _ q617
   have q619 := HeckeWeil.Money.payLeft _ _ _ q339 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q618)
   have q625 := fun (q298 : q9 = q299 → q300 = -q301 → q302 = q303 → Real.log 1 = 0 → Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0) → Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0) = HeckeWeil.Money.scale 22 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → q31 = q4 → q12 = q304 → q305 = q306 → q291 = q307 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → q31 ≤ q16 → q302 ≤ q301 → 0 < q4 → q12 < q292 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q308 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q309 ≤ q16) (q310 : q34 ≤ q28) (q311 : q34 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q36) (q312 : 0 < q4) (q313 : q291 = q307) (q314 : q305 = q306)
     (q315 : q12 = q304) (q316 : q302 ≤ q301) (q317 : q31 ≤ q16) (q318 : q31 = q4) (q319 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q36) (q320 : HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q321 : Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0) = HeckeWeil.Money.scale 22 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q322 : Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
     (HeckeWeil.Money.NormLemma.qp 4194303 0)) (q323 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q324 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) (q325 : Real.log 1 = 0) (q326 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q327 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q328 : q302 = q303) (q329 : q300 = -q301) (q330 : q9 = q299) (q331 : @LT.lt ℝ _ 0 1) => have q365 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q360 q364 (HeckeWeil.Money.flipEq _ _ q330) :);
     have q375 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q369 q374 (HeckeWeil.Money.weakenEq _ _ q329) :); have q385 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q382 q384 (HeckeWeil.Money.flipEq _ _ q328) :);
     have q403 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q397 q402 (@HeckeWeil.Money.flipEq _ _ q327) :); have q407 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q401 (HeckeWeil.Money.payRight _ _ _ q395 _ q406) (@HeckeWeil.Money.flipEq _ _ q326) :);
     have q408 := (HeckeWeil.Money.stepLL _ _ _ q385 (HeckeWeil.Money.stepLL _ _ _ q403 q407) :); have q409 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q365 q375) q408 :);
     have q415 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q414 (@HeckeWeil.Money.payZero 8711228593176024664662389950253266213273599999999999999999999999999999999999999999999999999999999880436553096418990698252166880265256560391880704 _)
     (HeckeWeil.Money.weakenEq _ _ q325) :); have q437 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q420 _ q418) q436 (@HeckeWeil.Money.weakenEq _ _ q322) :); have q448 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q420 _ q435) q447 (@HeckeWeil.Money.weakenEq _ _ q321) :); have q449 := (HeckeWeil.Money.stepLL _ _ _ q415 (HeckeWeil.Money.stepLL _ _ _ q437 q448) :); have q456 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q429 _ q452) q455 (HeckeWeil.Money.flipEq _ _ q318) :); have q470 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q463 q465) q469 (HeckeWeil.Money.flipEq _ _ q315) :);
     have q480 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q473 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q477 q479) (HeckeWeil.Money.weakenEq _ _ q314) :); have q481 := (HeckeWeil.Money.stepLL _ _ _ q456 (HeckeWeil.Money.stepLL _ _ _ q470 q480) :);
     have q482 := (HeckeWeil.Money.stepLL _ _ _ q409 (HeckeWeil.Money.stepLL _ _ _ q449 q481) :); have q495 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q487 q494 (HeckeWeil.Money.weakenEq _ _ q313) :);
     have q509 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q505 q508 (@HeckeWeil.Money.flipEq q34 _ q311) :); have q525 := (HeckeWeil.Money.stepLT _ _ _ q509 (HeckeWeil.Money.payLt _ _ _ _ _ _ q519 q524 q323) :);
     have q539 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 41932462172633547900142478839057736253399105536 _ q526 q534 _ (@HeckeWeil.Money.payRight 41932462172633547900142478839057736253399105536 _ _ q506 _
     (@HeckeWeil.Money.payRight 41932462172633547900142478839057736253399105536 _ _ q514 _ q405))) q538 q319 :); have q549 := (HeckeWeil.Money.stepLL _ _ _ q539 (HeckeWeil.Money.payLe _ _ _ _ _ _ q544 q548 q317) :);
     have q550 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q528 q535 q320) q549 :); have q551 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q495 q525) q550 :);
     have q559 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q556 (HeckeWeil.Money.payLeft _ _ _ q558 _ q557) q316 :); have q562 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 1315395517569579724364020882488243198204313599999999999999999999999999999999999999999999999999999988277721305626933328357591503617771914882315693809 _) (HeckeWeil.Money.payLeft _ _ _ q558 _ q561) q312 :);
     have q569 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q567 (HeckeWeil.Money.payRight _ _ _ q566 _ q568) q310 :); have q570 := (HeckeWeil.Money.stepLT _ _ _ q559 (HeckeWeil.Money.stepTL _ _ _ q562 q569) :);
     have q620 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q616 (HeckeWeil.Money.payLeft _ _ _ q357 _ q619) q308 :); have q624 := (fun (q332 : q12 < q292) => have q589 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q576
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q584 q588) q332 :); have q602 := (q298 q330 q329 q328 q325 q322 q321 q318 q315 q314 q313 q324 q320 q317 q316 q312 q332 :); have q603 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q601 2) q331 q602 :); have q621 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q592 q600 q603) q620 :); have q622 := (HeckeWeil.Money.stepTT _ _ _ q570 (HeckeWeil.Money.stepTL _ _ _ q589 q621) :); have q623 := (HeckeWeil.Money.stepLT _ _ _ q482
     (HeckeWeil.Money.stepTT _ _ _ q551 q622) :); (HeckeWeil.Money.crash _ q623 :) :); (HeckeWeil.Money.refuteLt _ _ q624 :)
   let q643 := HeckeWeil.Money.scale 12988416 q4
   let q644 := q643 + HeckeWeil.Money.scale 86016 (Real.log 1)
   let q645 := HeckeWeil.Money.scale 86016 q9
   let q646 := HeckeWeil.Money.scale 86016 q12
   let q647 := q644 + (q645 + q646)
   let q648 := HeckeWeil.Money.scale 86016 q301
   let q649 := q648 + HeckeWeil.Money.scale 9342988 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q650 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2335747 1) _ (HeckeWeil.Money.payLeaf 8601600 4386816 q16)
   have q651 := HeckeWeil.Money.payLeft _ _ _ q647 _ (HeckeWeil.Money.payLeft _ _ _ q649 _ q650)
   let q652 := HeckeWeil.Money.scale 86016 q20 + HeckeWeil.Money.scale 86016 q300
   let q653 := HeckeWeil.Money.scale 86016 q305
   let q654 := q653 + HeckeWeil.Money.scale 86016 q291
   let q655 := HeckeWeil.Money.scale 12988416 q31
   let q656 := HeckeWeil.Money.scale 86016 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0)) + q655
   let q657 := q656 + (HeckeWeil.Money.scale 86016 q302 + (HeckeWeil.Money.scale 860160 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 86016 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))))
   let q658 := q652 + q654 + q657
   let q659 := HeckeWeil.Money.scale 2335747 1 + HeckeWeil.Money.scale 8601600 q16
   let q660 := q659 + q649
   have q661 := HeckeWeil.Money.payScale 86016 51 (q660 + q647 + q658) (HeckeWeil.Money.scale 2335747 1 + HeckeWeil.Money.scale 12988416 q16 + q649 + q647 + q658) q16 (HeckeWeil.Money.payLeft _ _ _ q658 _ q651)
   have q662 := HeckeWeil.Money.payRight _ _ _ q660 _ (@HeckeWeil.Money.payRight 86016 _ _ q644 q9 (@HeckeWeil.Money.payLeft 86016 q645 _ q646 q9 (@HeckeWeil.Money.payLeaf 86016 86016 q9)))
   have q664 := HeckeWeil.Money.payLeft _ _ _ q657 _ (@HeckeWeil.Money.payLeft 86016 _ q652 q654 q300 (@HeckeWeil.Money.payRight 86016 q370 _ _ q300 (@HeckeWeil.Money.payLeaf 0 86016 q300)))
   let q665 := HeckeWeil.Money.scale 172032 q9 + q646
   let q666 := q644 + q665
   have q667 := HeckeWeil.Money.payRight _ _ _ (q660 + q666) _ q664
   have q668 := HeckeWeil.Money.payLeft _ _ _ q666 _ (@HeckeWeil.Money.payRight 86016 _ q649 q659 q301 (@HeckeWeil.Money.payLeft 86016 q376 q648 _ q301 (@HeckeWeil.Money.payLeaf 0 86016 q301)))
   let q669 := HeckeWeil.Money.scale 86016 q20 + q370 + q654
   let q670 := q669 + q657
   have q671 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q670 _ q668)
   let q673 := q376 + HeckeWeil.Money.scale 9342988 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q674 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2335747 1) _ (HeckeWeil.Money.payLeaf 0 8601600 q16)
   have q675 := HeckeWeil.Money.payLeft _ _ _ q666 _ (HeckeWeil.Money.payLeft _ _ _ q673 _ q674)
   let q676 := HeckeWeil.Money.scale 2335747 1 + q43
   let q677 := q676 + q673
   let q678 := q677 + q666
   have q679 := HeckeWeil.Money.payScale 86016 100 (q678 + q670) (q659 + q673 + q666 + q670) q16 (HeckeWeil.Money.payLeft _ _ _ q670 _ q675)
   have q680 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 860160 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 86016 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))) _
     (HeckeWeil.Money.payLeaf 86016 86016 q302)
   have q681 := HeckeWeil.Money.payRight _ _ _ q669 _ (HeckeWeil.Money.payRight _ _ _ q656 _ q680)
   have q683 := HeckeWeil.Money.payRight _ _ _ q677 _ (@HeckeWeil.Money.payLeft 86016 _ q644 q665 _ (@HeckeWeil.Money.payRight 86016 _ _ q643 _ (@HeckeWeil.Money.payLeaf 0 86016 _)))
   let q684 := HeckeWeil.Money.scale 172032 q302
   let q685 := q684 + (HeckeWeil.Money.scale 860160 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 86016 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)))
   let q686 := q656 + q685
   have q687 := HeckeWeil.Money.payLeft _ _ _ (q669 + q686) _ q683
   have q690 := HeckeWeil.Money.payRight _ _ _ q669 _ (@HeckeWeil.Money.payLeft 86016 _ q656 q685 _ (@HeckeWeil.Money.payLeft 86016 _ _ q655 _ (@HeckeWeil.Money.payLeaf 0 86016 _)))
   let q691 := q643 + HeckeWeil.Money.scale 0 (Real.log 1) + q665
   let q692 := q677 + q691
   let q693 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0)) + q655
   have q694 := HeckeWeil.Money.payLeaf 860160 860160 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q695 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 86016 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))) _ q694
   have q696 := HeckeWeil.Money.payRight _ _ _ q693 _ (HeckeWeil.Money.payRight _ _ _ q684 _ q695)
   have q697 := HeckeWeil.Money.payRight _ _ _ q692 _ (HeckeWeil.Money.payRight _ _ _ q669 _ q696)
   let q698 := q684 + (HeckeWeil.Money.scale 1720320 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 86016 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)))
   let q699 := q669 + (q693 + q698)
   let q700 := q692 + q699
   have q701 := HeckeWeil.Money.payScale 86016 10 (q692 + (q669 + (q693 + q685))) q700 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q697
   have q702 := HeckeWeil.Money.payLeaf 86016 86016 (Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0))
   have q703 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1720320 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q702
   have q704 := HeckeWeil.Money.payRight _ _ _ q693 _ (HeckeWeil.Money.payRight _ _ _ q684 _ q703)
   have q705 := HeckeWeil.Money.payRight _ _ _ q692 _ (HeckeWeil.Money.payRight _ _ _ q669 _ q704)
   have q707 := HeckeWeil.Money.payLeft _ _ _ q691 _ (@HeckeWeil.Money.payRight 1892352 q673 _ q676 _ (@HeckeWeil.Money.payRight 1892352 _ _ q376 _ (@HeckeWeil.Money.payLeaf 9342988 1892352 _)))
   let q708 := q376 + HeckeWeil.Money.scale 11235340 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q709 := q676 + q708
   have q710 := HeckeWeil.Money.payScale 86016 22 q700 (q709 + q691 + q699) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q699 _ q707)
   have q711 := HeckeWeil.Money.payRight _ _ _ q709 _ (@HeckeWeil.Money.payLeft 86016 _ q644 q665 _ (@HeckeWeil.Money.payRight 86016 _ _ q643 _ (@HeckeWeil.Money.payLeaf 0 86016 _)))
   have q712 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q710 (HeckeWeil.Money.payLeft _ _ _ q699 _ q711)
   have q714 := HeckeWeil.Money.payRight _ _ _ q709 _ (@HeckeWeil.Money.payLeft 12988416 _ q644 q665 q4 (@HeckeWeil.Money.payLeft 12988416 q90 q643 _ q4 (@HeckeWeil.Money.payLeaf 0 12988416 q4)))
   have q715 := HeckeWeil.Money.payRight _ _ _ q669 _ (@HeckeWeil.Money.payLeft 12988416 q693 _ q698 q31 (@HeckeWeil.Money.payRight 12988416 q655 _ _ q31 (@HeckeWeil.Money.payLeaf 12988416 12988416 q31)))
   let q716 := q90 + HeckeWeil.Money.scale 86016 (Real.log 1)
   let q717 := q709 + (q716 + q665)
   have q719 := HeckeWeil.Money.payRight _ _ _ q709 _ (@HeckeWeil.Money.payRight 86016 _ q665 q716 q9 (@HeckeWeil.Money.payLeft 86016 q645 _ q646 q9 (@HeckeWeil.Money.payLeaf 86016 86016 q9)))
   let q720 := HeckeWeil.Money.scale 25976832 q31
   let q721 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0)) + q720 + q698
   let q722 := q457 + q654 + q721
   have q723 := HeckeWeil.Money.payLeft _ _ _ q721 _ (@HeckeWeil.Money.payLeft 86016 q457 _ q654 q20 (@HeckeWeil.Money.payLeft 86016 q98 _ q370 q20 (@HeckeWeil.Money.payLeaf 0 86016 q20)))
   have q724 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q722 _ q719) (HeckeWeil.Money.payRight _ _ _ q717 _ q723)
   have q725 := HeckeWeil.Money.payRight _ _ _ q709 _ (@HeckeWeil.Money.payRight 86016 _ _ q716 q12 (@HeckeWeil.Money.payRight 86016 q646 _ q645 q12 (@HeckeWeil.Money.payLeaf 86016 86016 q12)))
   have q728 := HeckeWeil.Money.payLeft _ _ _ q721 _ (@HeckeWeil.Money.payRight 86016 _ q654 q457 q305 (@HeckeWeil.Money.payLeft 86016 q475 q653 _ q305 (@HeckeWeil.Money.payLeaf 0 86016 q305)))
   let q729 := q716 + (q645 + HeckeWeil.Money.scale 172032 q12)
   let q730 := q709 + q729
   have q731 := HeckeWeil.Money.payRight _ _ _ q98 _ (HeckeWeil.Money.payLeaf 0 86016 q300)
   have q732 := HeckeWeil.Money.payLeft _ _ _ (q475 + HeckeWeil.Money.scale 86016 q291) _ q731
   have q733 := HeckeWeil.Money.payRight _ _ _ q730 _ (HeckeWeil.Money.payLeft _ _ _ q721 _ q732)
   have q734 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 86016 q300) _ (HeckeWeil.Money.payLeaf 0 86016 q20)
   have q735 := HeckeWeil.Money.payLeft _ _ _ (q475 + HeckeWeil.Money.scale 86016 q291) _ q734
   have q736 := HeckeWeil.Money.payRight _ _ _ q730 _ (HeckeWeil.Money.payLeft _ _ _ q721 _ q735)
   have q738 := HeckeWeil.Money.payLeft _ _ _ q721 _ (@HeckeWeil.Money.payRight 86016 _ _ q652 q291 (@HeckeWeil.Money.payRight 86016 q488 _ q475 q291 (@HeckeWeil.Money.payLeaf 0 86016 q291)))
   have q739 := HeckeWeil.Money.payLeaf 0 86016 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0))
   have q740 := HeckeWeil.Money.payLeft _ _ _ q698 _ (HeckeWeil.Money.payLeft _ _ _ q720 _ q739)
   have q741 := HeckeWeil.Money.payRight _ _ _ (q652 + (q475 + q488)) _ q740
   let q742 := HeckeWeil.Money.scale 86016 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0)) + q720
   let q743 := q742 + q698
   have q744 := HeckeWeil.Money.payLeft _ _ _ q743 _ (@HeckeWeil.Money.payRight 86016 _ _ q652 q305 (@HeckeWeil.Money.payLeft 86016 q475 q653 q488 q305 (@HeckeWeil.Money.payLeaf 0 86016 q305)))
   have q745 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q730 _ q741) (HeckeWeil.Money.payRight _ _ _ q730 _ q744)
   have q747 := HeckeWeil.Money.payLeft _ _ _ q729 _ (@HeckeWeil.Money.payLeft 2335747 _ q676 q708 _ (@HeckeWeil.Money.payLeft 2335747 _ _ q43 _ (@HeckeWeil.Money.payLeaf 0 2335747 _)))
   let q748 := q652 + (q653 + q488)
   let q749 := q748 + q743
   let q750 := HeckeWeil.Money.scale 0 1 + q43
   let q751 := q750 + q708 + q729 + q749
   have q752 := HeckeWeil.Money.payScale 337 6931 q751 (q730 + q749) 1 (HeckeWeil.Money.payLeft _ _ _ q749 _ q747)
   have q753 := HeckeWeil.Money.payLeft _ _ _ q729 _ (@HeckeWeil.Money.payRight 3370000 q708 _ q750 _ (@HeckeWeil.Money.payRight 3370000 _ _ q376 _ (@HeckeWeil.Money.payLeaf 11235340 3370000 _)))
   let q754 := q750 + (q376 + HeckeWeil.Money.scale 14605340 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q729
   let q755 := q754 + q749
   have q756 := HeckeWeil.Money.payScale 337 10000 q751 q755 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q749 _ q753)
   let q757 := q748 + (q742 + q685)
   let q758 := q754 + q757
   have q759 := HeckeWeil.Money.payScale 210 4096 q758 q755 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (@HeckeWeil.Money.payRight 860160 _ q749 q754 _ (@HeckeWeil.Money.payRight 860160 _ q743 q748 _
     (@HeckeWeil.Money.payRight 860160 q685 q698 q742 _ (HeckeWeil.Money.payRight _ _ _ q684 _ q695))))
   have q760 := HeckeWeil.Money.payLeaf 14605340 3994620 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q761 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payRight _ _ _ q376 _ q760)
   have q762 := HeckeWeil.Money.payLeft _ _ _ q757 _ (HeckeWeil.Money.payLeft _ _ _ q729 _ q761)
   let q763 := q376 + HeckeWeil.Money.scale 18599960 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q764 := q750 + q763 + q729
   have q765 := HeckeWeil.Money.payScale 210 19022 q758 (q764 + q757) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q762
   have q768 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 86016 (Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0))) _ (HeckeWeil.Money.payLeaf 12988416 12988416 q31)
   have q769 := HeckeWeil.Money.payRight _ _ _ q748 _ (HeckeWeil.Money.payLeft _ _ _ q685 _ q768)
   have q770 := HeckeWeil.Money.payLeft _ _ _ q729 _ (@HeckeWeil.Money.payLeft 12988416 q750 _ q763 q16 (@HeckeWeil.Money.payRight 12988416 q43 _ _ q16 (@HeckeWeil.Money.payLeaf 0 12988416 q16)))
   have q771 := HeckeWeil.Money.payLeft _ _ _ (q748 + q686) _ q770
   have q773 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18599960 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 86016 q301)
   let q774 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 12988416 q16
   have q775 := HeckeWeil.Money.payLeft _ _ _ q729 _ (HeckeWeil.Money.payRight _ _ _ q774 _ q773)
   let q776 := q748 + q657
   let q778 := q774 + (q648 + HeckeWeil.Money.scale 18599960 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q779 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 86016 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 12988416 q4)
   have q780 := HeckeWeil.Money.payLeft _ _ _ (q645 + HeckeWeil.Money.scale 172032 q12) _ q779
   have q781 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payRight _ _ _ q778 _ q780)
   have q783 := HeckeWeil.Money.payRight _ _ _ q778 _ (@HeckeWeil.Money.payRight 86016 _ _ q644 q12 (@HeckeWeil.Money.payRight 86016 q646 _ q645 q12 (@HeckeWeil.Money.payLeaf 86016 86016 q12)))
   have q784 := HeckeWeil.Money.payLeaf 18599960 86016 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q785 := HeckeWeil.Money.payRight _ _ _ q774 _ (HeckeWeil.Money.payRight _ _ _ q648 _ q784)
   have q786 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payLeft _ _ _ q647 _ q785)
   let q787 := q774 + (q648 + HeckeWeil.Money.scale 18685976 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q647
   have q788 := HeckeWeil.Money.payScale 86016 1 (q778 + q647 + q776) (q787 + q776) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q786
   have q789 := HeckeWeil.Money.payLeft _ _ _ q657 _ (@HeckeWeil.Money.payRight 86016 _ q654 q652 q291 (@HeckeWeil.Money.payRight 86016 q488 _ q653 q291 (@HeckeWeil.Money.payLeaf 0 86016 q291)))
   have q790 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q788 (HeckeWeil.Money.payRight _ _ _ q787 _ q789)
   have q792 := HeckeWeil.Money.payLeft _ _ _ q647 _ (@HeckeWeil.Money.payRight 9342988 q649 _ q774 _ (@HeckeWeil.Money.payRight 9342988 _ _ q648 _ (@HeckeWeil.Money.payLeaf 9342988 9342988 _)))
   have q793 := HeckeWeil.Money.payScale 2335747 4 (q774 + q649 + q647 + q658) (q787 + q658) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q658 _ q792)
   have q794 := HeckeWeil.Money.payLeft _ _ _ q647 _ (@HeckeWeil.Money.payLeft 2335747 q774 _ q649 _ (@HeckeWeil.Money.payLeft 2335747 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 2335747 _)))
   have q800 := fun (q626 : q9 = q299) (q627 : q300 = -q301) (q628 : q302 = q303) (q629 : Real.log 1 = 0) (q630 : Real.log (HeckeWeil.Money.NormLemma.qp 399999999999999999999 0) = HeckeWeil.Money.scale 10 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0)) (q631 : Real.log (HeckeWeil.Money.NormLemma.qp 4194303 0) = HeckeWeil.Money.scale 22 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
     (q632 : q31 = q4) (q633 : q12 = q304) (q634 : q305 = q306) (q635 : q291 = q307) (q636 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q637 : HeckeWeil.Money.scale 4096
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q638 : q31 ≤ q16) (q639 : q302 ≤ q301) (q640 : 0 < q4) (q641 : q12 < q292) =>
     have q663 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q661 (HeckeWeil.Money.payLeft _ _ _ q658 _ q662) (HeckeWeil.Money.flipEq _ _ q626) :); have q672 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q667 q671 (HeckeWeil.Money.weakenEq _ _ q627) :);
     have q682 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q679 (HeckeWeil.Money.payRight _ _ _ q678 _ q681) (HeckeWeil.Money.flipEq _ _ q628) :); have q688 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q687 (@HeckeWeil.Money.payZero 86016 _)
     (HeckeWeil.Money.weakenEq _ _ q629) :); have q689 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q663 q672) (HeckeWeil.Money.stepLL _ _ _ q682 q688) :); have q706 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q692 _ q690) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q701 q705) (@HeckeWeil.Money.weakenEq _ _ q630) :); have q713 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q705 q712 (@HeckeWeil.Money.weakenEq _ _ q631) :);
     have q718 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q699 _ q714) (HeckeWeil.Money.payRight _ _ _ q717 _ q715) (HeckeWeil.Money.flipEq _ _ q632) :); have q726 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q724
     (HeckeWeil.Money.payLeft _ _ _ q722 _ q725) (HeckeWeil.Money.flipEq _ _ q633) :); have q727 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q706 q713) (HeckeWeil.Money.stepLL _ _ _ q718 q726) :);
     have q737 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q730 _ q728) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q733 q736) (HeckeWeil.Money.weakenEq _ _ q634) :); have q746 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q730 _ q738) q745 (HeckeWeil.Money.weakenEq _ _ q635) :); have q766 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q752 q756 q636)
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q759 q765 q637) :); have q767 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q737 q746) q766 :); have q772 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q764 _ q769) q771 q638 :); have q777 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 86016 _ _ _ q302 (@HeckeWeil.Money.payRight 86016 q657 q686 q748 q302
     (HeckeWeil.Money.payRight _ _ _ q656 _ q680))) (HeckeWeil.Money.payLeft _ _ _ q776 _ q775) q639 :); have q782 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 12988416 _) q781 q640 :);
     have q791 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q776 _ q783) q790 q641 :); have q799 := (fun (q642 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q795 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q793 (HeckeWeil.Money.payLeft _ _ _ q658 _ q794) q642 :); have q796 := (HeckeWeil.Money.stepTT _ _ _ q782 (HeckeWeil.Money.stepTT _ _ _ q791 q795) :);
     have q797 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q772 q777) q796 :); have q798 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q689 q727) (HeckeWeil.Money.stepTT _ _ _ q767 q797) :);
     (HeckeWeil.Money.crash _ q798 :) :); (HeckeWeil.Money.refuteLt _ _ q799 :)
   let q802 := HeckeWeil.Money.NormLemma.qp 99 0 * q16
   have q806 := fun (q801 : 0 < q802) => have q805 := (fun (q803 : q16 ≤ 0) => have q804 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q16) q803 :); (HeckeWeil.Money.absurdLe _ _ q804 q801 :) :);
     (HeckeWeil.Money.refuteLe _ _ q805 :)
   let q808 := HeckeWeil.Money.scale 1 q802
   let q813 := HeckeWeil.Money.scale 100 q4 + HeckeWeil.Money.scale 100 q31
   let q814 := q43 + q808 + q813
   have q815 := HeckeWeil.Money.payScale 1 100 q814 (q303 + q808 + q813) q16 (@HeckeWeil.Money.payLeft 100 _ _ _ q16 (@HeckeWeil.Money.payLeft 100 q43 q303 q808 q16 (@HeckeWeil.Money.payLeaf 0 100 q16)))
   have q816 := HeckeWeil.Money.payScale 1 1 q814 (q43 + HeckeWeil.Money.scale 2 q802 + q813) q802 (@HeckeWeil.Money.payLeft 1 _ _ q813 q802 (@HeckeWeil.Money.payRight 1 q808 _ q43 q802 (@HeckeWeil.Money.payLeaf 1 1 q802)))
   have q818 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 100 q31) _ (HeckeWeil.Money.payLeaf 0 100 q4)
   have q819 := HeckeWeil.Money.payRight _ _ _ (q43 + HeckeWeil.Money.scale 2 q802) _ q818
   have q820 := HeckeWeil.Money.payRight _ _ _ (q43 + HeckeWeil.Money.scale 2 q802) _ (@HeckeWeil.Money.payRight 100 _ _ q90 q31 (@HeckeWeil.Money.payLeaf 100 100 q31))
   have q827 := fun (q807 : q808 = q303) (q809 : q31 = q4) (q810 : q31 ≤ q16) (q811 : 0 < q4) => have q817 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q815 q816 (HeckeWeil.Money.flipEq _ _ q807) :);
     have q821 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q819 q820 (HeckeWeil.Money.flipEq _ _ q809) :); have q822 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q820 (@HeckeWeil.Money.payLeft 100 _ _ _ q16 (@HeckeWeil.Money.payLeft 100 q43 q303 _ q16
     (@HeckeWeil.Money.payLeaf 0 100 q16))) q810 :); have q826 := (fun (q812 : q802 ≤ 0) => have q823 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q813 q802 (@HeckeWeil.Money.payRight 1 q808 _ q303 q802
     (@HeckeWeil.Money.payLeaf 1 1 q802))) (@HeckeWeil.Money.payZero 1 _) q812 :); have q824 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 99 _ _ _ _ q4 (@HeckeWeil.Money.payZero 100 _)
     (@HeckeWeil.Money.payRight 100 _ q813 _ q4 q818) q811) q823 :); have q825 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q817 q821) (HeckeWeil.Money.stepLT _ _ _ q822 q824) :); (HeckeWeil.Money.crash _ q825 :) :);
     (HeckeWeil.Money.refuteLe _ _ q826 :)
   have q828 := HeckeWeil.Money.protectCut _ q827 (HeckeWeil.Money.DB.mulScale 99 0 q16) (HeckeWeil.Money.DB.rpLog _ _ _ q93 q94) q194 (HeckeWeil.Money.DB.mulPP _ _ q154 q162)
   have q829 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q16) 128 (HeckeWeil.Money.protectCut _ q806 q828)
   have q830 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _
     (HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q7 99))
   have q831 := HeckeWeil.Money.Translate.r_le _ _ _ _ q830 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q832 := HeckeWeil.Money.Translate.yes _ _ q831 (@And.left _ _ (@P_bounds u))
   have q833 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q111) q832
   have q834 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame (ParamV.P u)) q833
   have q835 := HeckeWeil.Money.DB.mulPP _ _ q834 (scale_pos c.q)
   have q836 := HeckeWeil.Money.DB.Same.pos (@HeckeWeil.Money.DB.scaleSame 399999999999999999999 0 _) q835
   have q837 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q111) q832
   have q838 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q839 := HeckeWeil.Money.LogConst.splitLog 4194303 1 22 0 rfl
   have q840 := HeckeWeil.Money.LogConst.splitLog 399999999999999999999 24 10 4194303 rfl
   have q841 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q842 := HeckeWeil.Money.protectCut _ q625 (HeckeWeil.Money.protectCut _ q800) q829 q220 q163 (HeckeWeil.Money.DB.mulPP _ _ q154 q162) (HeckeWeil.Money.DB.mulLogP _ _ q836) (HeckeWeil.Money.DB.mulLogP _ _ q835)
     (HeckeWeil.Money.DB.mulLogP _ _ q113) q837 q194 (HeckeWeil.Money.DB.rpLog _ _ _ q93 q94) (@HeckeWeil.Money.DB.logPosLe _ q3
     (@Real.exp_pos _) q161) q838 q839 q840 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q841 (HeckeWeil.Money.DB.powLog q7 100) (Real.log_inv (ParamV.P u))
     (HeckeWeil.Money.DB.powLog q7 51) HeckeWeil.Money.DB.onePos
   have q845 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log 1)
   have q846 := HeckeWeil.Money.payLeft _ _ _ q14 _ (HeckeWeil.Money.payRight _ _ _ q5 _ q845)
   let q847 := q24 + (q27 + q223)
   let q848 := q847 + q206
   have q849 := HeckeWeil.Money.payLeft _ _ _ q848 _ (HeckeWeil.Money.payRight _ _ _ q230 _ q846)
   have q850 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1179418683747972714364056389358508620906496 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q851 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q850
   have q852 := HeckeWeil.Money.payLeft _ _ _ q15 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q851)
   let q853 := q198 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q15
   have q854 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q230 + q15 + q848) (q853 + q848) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q848 _ q852)
   have q855 := HeckeWeil.Money.payLeft _ _ _ q39 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q32 _ q134)
   have q856 := HeckeWeil.Money.payRight _ _ _ q853 _ (HeckeWeil.Money.payRight _ _ _ q847 _ q855)
   let q867 := HeckeWeil.Money.scale 17724 q12
   let q868 := q867 + HeckeWeil.Money.scale 17724 q20
   let q869 := HeckeWeil.Money.scale 17724 q23
   let q870 := HeckeWeil.Money.scale 17724 q26
   let q871 := HeckeWeil.Money.scale 177240 q31
   let q872 := q870 + q871
   let q873 := q868 + (q869 + q872)
   have q874 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeaf 0 903924 q16)
   let q875 := HeckeWeil.Money.scale 177240 q4
   let q876 := HeckeWeil.Money.scale 17724 q9
   let q877 := q875 + q876
   let q878 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q877
   have q879 := HeckeWeil.Money.payLeft _ _ _ q873 _ (HeckeWeil.Money.payLeft _ _ _ q878 _ q874)
   let q880 := HeckeWeil.Money.scale 6931 1 + q43
   have q881 := HeckeWeil.Money.payScale 17724 51 (q880 + q878 + q873) (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 903924 q16 + q878 + q873) q16 q879
   have q882 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 17724 q876 _ q875 q9 (@HeckeWeil.Money.payLeaf 17724 17724 q9))
   have q883 := HeckeWeil.Money.payLeft _ _ _ q873 _ (HeckeWeil.Money.payRight _ _ _ q880 _ q882)
   let q885 := HeckeWeil.Money.scale 35448 q9
   let q886 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q875 + q885)
   let q887 := q880 + q886
   have q888 := HeckeWeil.Money.payRight _ _ _ q887 _ (@HeckeWeil.Money.payRight 17724 _ _ q868 q23 (@HeckeWeil.Money.payLeft 17724 q56 q869 q872 q23 (@HeckeWeil.Money.payLeaf 0 17724 q23)))
   let q889 := q868 + (q56 + q872)
   have q890 := HeckeWeil.Money.payLeft _ _ _ q889 _ (@HeckeWeil.Money.payLeft 726684 q880 _ q886 q16 (@HeckeWeil.Money.payRight 726684 q43 _ _ q16 (@HeckeWeil.Money.payLeaf 0 726684 q16)))
   let q891 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 726684 q16
   have q892 := HeckeWeil.Money.payScale 17724 41 (q887 + q889) (q891 + q886 + q889) q16 q890
   have q894 := HeckeWeil.Money.payLeft _ _ _ q885 _ (HeckeWeil.Money.payLeaf 0 177240 q4)
   have q895 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q894
   have q896 := HeckeWeil.Money.payLeft _ _ _ q889 _ (HeckeWeil.Money.payRight _ _ _ q891 _ q895)
   have q897 := HeckeWeil.Money.payRight _ _ _ q868 _ (@HeckeWeil.Money.payRight 177240 q872 _ q56 q31 (@HeckeWeil.Money.payRight 177240 q871 _ q870 q31 (@HeckeWeil.Money.payLeaf 177240 177240 q31)))
   let q898 := q891 + (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q90 + q885))
   have q900 := HeckeWeil.Money.payRight _ _ _ q90 _ (HeckeWeil.Money.payLeaf 17724 17724 q9)
   have q901 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q900
   let q902 := HeckeWeil.Money.scale 354480 q31
   have q903 := HeckeWeil.Money.payLeft _ _ _ (q867 + q98 + (q56 + (q870 + q902))) _ (HeckeWeil.Money.payRight _ _ _ q891 _ q901)
   have q904 := HeckeWeil.Money.payRight _ _ _ q867 _ (HeckeWeil.Money.payLeaf 0 17724 q20)
   have q905 := HeckeWeil.Money.payLeft _ _ _ (q56 + (q870 + q902)) _ q904
   have q906 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q903 (HeckeWeil.Money.payRight _ _ _ q898 _ q905)
   let q907 := q90 + q876
   let q908 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q907
   let q909 := q891 + q908
   have q910 := HeckeWeil.Money.payLeft _ _ _ (q56 + (q870 + q902)) _ (@HeckeWeil.Money.payLeft 17724 q867 _ q98 q12 (@HeckeWeil.Money.payLeaf 17724 17724 q12))
   let q912 := HeckeWeil.Money.scale 35448 q12
   have q913 := HeckeWeil.Money.payRight _ _ _ (q912 + q98) _ (@HeckeWeil.Money.payRight 17724 _ _ q56 q26 (@HeckeWeil.Money.payLeft 17724 q121 q870 q902 q26 (@HeckeWeil.Money.payLeaf 0 17724 q26)))
   have q914 := HeckeWeil.Money.payLeft _ _ _ (q121 + q902) _ (HeckeWeil.Money.payLeaf 0 17724 q23)
   have q915 := HeckeWeil.Money.payRight _ _ _ (q912 + q98) _ q914
   have q916 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q909 _ q915) (@HeckeWeil.Money.payRight 17724 _ _ q909 q20 (@HeckeWeil.Money.payLeft 17724 _ _ _ q20 (@HeckeWeil.Money.payRight 17724 q98 _ q912 q20
     (HeckeWeil.Money.payLeaf 0 17724 q20))))
   let q920 := q912 + HeckeWeil.Money.scale 17724 q20
   let q921 := q920 + (q869 + (q121 + q902))
   have q922 := HeckeWeil.Money.payLeft _ _ _ q921 _ (@HeckeWeil.Money.payLeft 6931 _ q891 q908 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   let q923 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 726684 q16
   let q924 := q923 + q908 + q921
   have q925 := HeckeWeil.Money.payScale 1 6931 q924 (q909 + q921) 1 q922
   have q926 := HeckeWeil.Money.payLeft _ _ _ q921 _ (@HeckeWeil.Money.payRight 10000 q908 _ q923 _ (@HeckeWeil.Money.payLeft 10000 _ _ q907 _ (@HeckeWeil.Money.payLeaf 27724 10000 _)))
   let q927 := q923 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q907)
   have q928 := HeckeWeil.Money.payScale 1 10000 q924 (q927 + q921) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q926
   have q929 := HeckeWeil.Money.payRight _ _ _ q920 _ (@HeckeWeil.Money.payRight 177240 _ _ q869 q31 (@HeckeWeil.Money.payRight 177240 q871 q902 q121 q31 (@HeckeWeil.Money.payLeaf 177240 177240 q31)))
   let q930 := q869 + (q121 + q871)
   let q931 := q920 + q930
   have q932 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeaf 726684 177240 q16)
   have q933 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q907) _ q932
   have q936 := HeckeWeil.Money.payLeft _ _ _ q876 _ (HeckeWeil.Money.payLeaf 0 177240 q4)
   have q937 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q936
   let q938 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 903924 q16
   have q939 := HeckeWeil.Money.payLeft _ _ _ q931 _ (HeckeWeil.Money.payRight _ _ _ q938 _ q937)
   have q941 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17724 q20) _ (HeckeWeil.Money.payLeaf 17724 17724 q12)
   let q942 := q938 + (HeckeWeil.Money.scale 37724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q877)
   have q943 := HeckeWeil.Money.payRight _ _ _ q942 _ (HeckeWeil.Money.payLeft _ _ _ q930 _ q941)
   let q944 := q868 + q930
   have q945 := HeckeWeil.Money.payLeaf 37724 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q946 := HeckeWeil.Money.payRight _ _ _ q938 _ (HeckeWeil.Money.payLeft _ _ _ q877 _ q945)
   let q947 := q938 + (HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q877)
   have q948 := HeckeWeil.Money.payScale 17724 1 (q942 + q944) (q947 + q944) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q944 _ q946)
   have q949 := HeckeWeil.Money.payRight _ _ _ q868 _ (@HeckeWeil.Money.payRight 17724 _ q872 q869 q26 (@HeckeWeil.Money.payLeft 17724 q121 q870 q871 q26 (@HeckeWeil.Money.payLeaf 0 17724 q26)))
   have q950 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q948 (HeckeWeil.Money.payRight _ _ _ q947 _ q949)
   have q951 := HeckeWeil.Money.payLeft _ _ _ q873 _ (@HeckeWeil.Money.payRight 27724 q878 _ q938 _ (@HeckeWeil.Money.payLeft 27724 _ _ q877 _ (@HeckeWeil.Money.payLeaf 27724 27724 _)))
   have q952 := HeckeWeil.Money.payScale 6931 4 (q938 + q878 + q873) (q947 + q873) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q951
   have q953 := HeckeWeil.Money.payLeft _ _ _ q873 _ (@HeckeWeil.Money.payLeft 6931 q938 _ q878 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 6931 _)))
   have q958 := fun (q857 : q9 = q299) (q858 : q23 = HeckeWeil.Money.scale 41 q16) (q859 : q31 = q4) (q860 : q12 = q304) (q861 : q26 = q23 + q20) (q862 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) (q863 : q31 ≤ q16) (q864 : 0 < q4) (q865 : q12 < HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q26) => have q884 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q881 q883
     (HeckeWeil.Money.flipEq _ _ q857) :); have q893 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q888 q892 (HeckeWeil.Money.weakenEq _ _ q858) :); have q899 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q896 (HeckeWeil.Money.payRight _ _ _ q898 _ q897)
     (HeckeWeil.Money.flipEq _ _ q859) :); have q911 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q906 (HeckeWeil.Money.payRight _ _ _ q909 _ q910) (HeckeWeil.Money.flipEq _ _ q860) :); have q917 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q909 _ q913) q916 (@HeckeWeil.Money.weakenEq q26 _ q861) :); have q918 := (HeckeWeil.Money.stepLL _ _ _ q899 (HeckeWeil.Money.stepLL _ _ _ q911 q917) :); have q919 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q884 q893) q918 :); have q934 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q927 _ q929) (HeckeWeil.Money.payLeft _ _ _ q931 _ q933) q863 :);
     have q935 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q925 q928 q862) q934 :); have q940 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 177240 _) q939 q864 :); have q957 := (fun
     (q866 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q954 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q943 q950 q865) (HeckeWeil.Money.payLt _ _ _ _ _ _ q952 q953 q866) :);
     have q955 := (HeckeWeil.Money.stepTT _ _ _ q935 (HeckeWeil.Money.stepTT _ _ _ q940 q954) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q919 q955) :) :); (HeckeWeil.Money.refuteLt _ _ q957 :)
   have q962 := HeckeWeil.Money.payLeft _ _ _ q40 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q30 _ q24 q28 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q29 q223 q27 q28
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q28)))
   let q963 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q197 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q15
   have q964 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
   have q965 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q197 _ q964)
   let q966 := q847 + q40
   have q967 := HeckeWeil.Money.payLeft _ _ _ q966 _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q965)
   have q968 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q963 _ q962) q967
   have q969 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 75482795759870253719299608918944551738015744 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q970 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q969
   have q971 := HeckeWeil.Money.payLeft _ _ _ q15 _ (HeckeWeil.Money.payRight _ _ _ q198 _ q970)
   let q972 := q853 + q966
   have q973 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q972 (q198 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q15 + q966) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q966 _ q971)
   have q974 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q968 (HeckeWeil.Money.payNeg _ _ _ _ q973)
   have q975 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q963 + q41) q972 q309 q974
   have q976 := HeckeWeil.Money.payLeaf 433860017824196540915802624475504469606399999999999999999999999999999999999999999999999999999999996133613065157890105974733331724094368655604027 1733 q16
   have q977 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q976
   have q978 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q977
   have q979 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payLeft _ _ _ q15 _ q978)
   have q984 := fun (q1 : (¬q2 * X u ^ 41 + (2 * C0 - -(2 * C0)) * (q2 / ParamV.P u) ≤ q2 * X u ^ 51 :)) => have q289 := (HeckeWeil.Money.Translate.no _ _ (HeckeWeil.Money.Translate.r_le _ _ _ _ q285 q288) q1 :);
     have q843 := (HeckeWeil.Money.protectCut _ q264 (HeckeWeil.Money.NormLemma.rr q237) (HeckeWeil.Money.refuteLe _ _ q289) (HeckeWeil.Money.protectCut _ q297 q842 q113) :); have q844 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
     (HeckeWeil.Money.Bridge.right q11) _ q242 _ (@HeckeWeil.Money.Bridge.dyadic _ q25 q26 (@HeckeWeil.Money.Bridge.right q25) 1) q113 q843 :); have q959 := (HeckeWeil.Money.protectCut _ q958 (HeckeWeil.Money.DB.powLog q7 51)
     (HeckeWeil.Money.DB.powLog q7 41) (HeckeWeil.Money.DB.rpLog _ _ _ q93 q94) (HeckeWeil.Money.DB.mulLogP _ _ q113) (HeckeWeil.Money.DB.mulLogP _ _ q129) HeckeWeil.Money.LogConst.lower q194
     (HeckeWeil.Money.DB.mulPP _ _ q154 q162) q844 :); have q960 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.Bridge.dyadic _ _ _ q601 2) HeckeWeil.Money.DB.onePos q959 :); have q961 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q849 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q854 q856) q960 :);
     have q980 := (HeckeWeil.Money.stepLL _ _ _ q961 (HeckeWeil.Money.payLe _ _ _ _ _ _ q975 q979 q829) :); have q981 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q225 q234 q844) q980 :);
     have q982 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q202 q221) q981 :); have q983 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q81 q132) (HeckeWeil.Money.stepTT _ _ _ q196 q982) :);
     (HeckeWeil.Money.crash _ q983 :)
   exact Classical.byContradiction q984)

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
