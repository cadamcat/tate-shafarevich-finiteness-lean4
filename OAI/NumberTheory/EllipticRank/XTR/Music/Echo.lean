-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Audition
public import OAI.NumberTheory.EllipticRank.XTR.Metric

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

open Tally

omit [Big G] in
theorem frame_mass (F : V.Frame) (i) :
    F.mass i = (F.low i).dim - (F.low i ⊓ F.high i).dim := by
  have t := Sub.dim_inf_add_sup (F.low i) (F.pre i)
  rw [sup_comm,F.join] at t
  have m : F.low i ⊓ F.pre i = F.low i ⊓ F.high i := by
    rw [← F.meet,← inf_assoc,inf_of_le_left (F.low_le_post i)]
  rw [m] at t
  unfold Frame.mass Frame.step
  linarith

omit [Big G] in
theorem corner (a b c d : V.Sub) (u : c ≤ a) (v : d ≤ b) :
    ((a ⊓ b) ⊓ (c ⊔ d)).dim = (c ⊓ b).dim + (a ⊓ d).dim - (c ⊓ d).dim := by
  rw [Flag.Rect.corner u v]
  have h := Sub.dim_inf_add_sup (c ⊓ b) (a ⊓ d)
  rw [inf_inf_inf_comm c b,inf_of_le_left u,inf_of_le_right v] at h
  linarith

abbrev Tile := Pitch ×ᵢ Pitch
abbrev row (i : Tile) := weight (ifst i)
abbrev col (i : Tile) := weight (isnd i)
abbrev after := Flag.above (grid receipt)

/-- Joint upper-rectangle mass. -/
def both (X Y : V.Flag) (a b : ℝˢ) := ((X.cut a) ⊓ (Y.cut b)).dim / V.dim

/-- Cell mass by inclusion-exclusion. -/
def portion (X Y : V.Flag) (i : Tile) :=
  both X Y (row i) (col i) -
  (both X Y (after (row i)) (col i) +
   both X Y (row i) (after (col i)) -
   both X Y (after (row i)) (after (col i)))

omit [Big G] in
theorem legal_both : Legal (@both G k C V) := by
  unfold both; simp only [div_eq_mul_inv]; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => Plot.app (Plot.app (Scale.legal_mul J_3) (Plot.app (Plot.app
    (Sub.legal_dim J_3) (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_3) (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app (Flag.legal_cut J_3) (legal_auto V J_3)) (Plot.app (Plot.asLegal a J_3) (Plot.app
    (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal a_2 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app
    (Plot.app (Flag.legal_cut J_3) (legal_auto V J_3)) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) a_3)))) (legal_auto (dim V)⁻¹ J_3)
omit [Big G] in
theorem legal_portion : Legal (@portion G k C V) := by unfold portion; (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q19 := grid receipt
                                                                                 let q20 := HFinset.pred q19.points
                                                                                 let q21 := Grain.index q19
                                                                                 have q23 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
                                                                                 have q27 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                                                 let q59 := Space.hom (internalSpace Dyn) (Space.witness (internalSpace Dyn))
                                                                                 exact fun (q1 : Probe) => have q61 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Obj.Flag V) (q5 : Plot q4) =>
                                                                                   have q58 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → Obj.Flag V) (q9 : Plot q8) => have q56 := (fun (q10 : Probe)
                                                                                   (q11 : NSA.Obj.El (Arr q10.obj q6.obj)) (q12 : NSA.Obj.El q10.obj → NSA.Obj.El Tile) (q13 : Plot q12) => have q14 := (Plot.app
                                                                                   (@legal_ieval_const q10.obj q6.obj q11 q10) (plot_id q10) :); have q15 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q10) q14 :); have q16 := (Plot.app
                                                                                   (@legal_both G k C V q10) (Plot.app (Plot.asLegal q5 q10) q15) :); have q17 := (Plot.app q16 (Plot.app (Plot.asLegal q9 q10) q14) :); have q22 := (fun
                                                                                   (q18 : NSA.Obj.El q10.obj) => @ival._proof_1 (fixed ℝ) q20 (ifst (q12 q18)) :); have q24 := (@legal_auto _ _ _ q23 (Transfer.Prog.push
                                                                                   ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
                                                                                   (fixed ℝ)) q20) q10 :); have q26 := (fun (q25 : NSA.Obj.El q10.obj) => @ifst._proof_1 q21 Pitch (q12 q25) :); have q28 := (@legal_auto _ _ _ q27
                                                                                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) Transfer.Prog.empty q21) Pitch) q10 :); have q29 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q28 q13 :);
                                                                                   have q30 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub q20) _ (fun i => ifst (q12 i)) q24
                                                                                   (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q29) :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ q17 (fun i => row (q12 i))
                                                                                   (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q30) :); have q33 := (fun (q32 : NSA.Obj.El q10.obj) => @ival._proof_1 (fixed ℝ) q20 (isnd (q12 q32)) :);
                                                                                   have q35 := (fun (q34 : NSA.Obj.El q10.obj) => @isnd._proof_1 Pitch q21 (q12 q34) :); have q36 := (@legal_auto _ _ _ q27 (Transfer.Prog.push
                                                                                   ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                   (GermKit.U.standard Type) Transfer.Prog.empty Pitch) q21) q10 :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q36 q13 :);
                                                                                   have q38 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub q20) _ (fun i => isnd (q12 i)) q24
                                                                                   (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q37) :); have q39 := (@Plot.app _ _ _ _ _ _ _ _ q31 (fun i => col (q12 i))
                                                                                   (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q38) :); have q41 := (fun (q40 : NSA.Obj.El q10.obj) => @Flag.above._proof_1 receipt q19 (row (q12 q40)) :);
                                                                                   have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q10 :); have q43 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                                   ℝ) _ _ (fun i => row (q12 i)) q42 (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q30) :); have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl (HFinset
                                                                                   (fixed ℝ))) q19.points q10 :); have q45 := (Transfer.Prog.plot_push _ (fun ρ => Finset ℝ) q43 q44 :); have q46 := (@Plot.app _ _ _ _ _ _ _ _ q17 (fun i =>
                                                                                   after (row (q12 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q45) :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ q46 (fun i => col (q12 i))
                                                                                   (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q38) :); have q49 := (fun (q48 : NSA.Obj.El q10.obj) => @Flag.above._proof_1 receipt q19 (col (q12 q48)) :);
                                                                                   have q50 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 (@Transfer.Prog.plot_push q10 _ _ _ _ _ (@Transfer.Prog.plot_push q10 (PUnit.{1}) _ _ _ _ q42
                                                                                   (@Transfer.Prog.plot_read _ _ _ _ _ _ q33 q38)) q44) :); have q51 := (@Plot.app _ _ _ _ _ _ _ _ q31 (fun i => after (col (q12 i))) q50 :);
                                                                                   have q52 := (Plot.app (Plot.app (@Scale.legal_add G q10) q47) q51 :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ q46 (fun i => after (col (q12 i))) q50 :);
                                                                                   have q54 := (Plot.app (Plot.app (@Scale.legal_sub G q10) q52) q53 :); (Plot.app (Plot.app (@Scale.legal_sub G q10) q39) q54 :) :); (@plot_fun q6 (fun i =>
                                                                                   NSA.Obj.El Tile) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn Tile) (fun i x =>
                                                                                   Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => both (q4 (ieval q7 i)) (q8 i) (row i_1) (col i_1) - (both (q4 (ieval q7 i)) (q8 i) (after (row i_1))
                                                                                   (col i_1) + both (q4 (ieval q7 i)) (q8 i) (row i_1) (after (col i_1)) - both (q4 (ieval q7 i)) (q8 i) (after (row i_1)) (after (col i_1)))) q56 :) :);
                                                                                   (@plot_fun q2 (fun i => Obj.Flag V) (fun i x => NSA.Obj.El Tile → Scale.R G) (Flag.space C) q59 (fun i => Flag.instLawSpace) (fun i x => instLawForallHom)
                                                                                   (fun i Y i_1 => both (q4 i) Y (row i_1) (col i_1) - (both (q4 i) Y (after (row i_1)) (col i_1) + both (q4 i) Y (row i_1) (after (col i_1)) - both (q4 i) Y
                                                                                   (after (row i_1)) (after (col i_1)))) q58 :) :); (@plot_fun q1 (fun i => Obj.Flag V) (fun i x => Obj.Flag V → NSA.Obj.El Tile → Scale.R G) (Flag.space C)
                                                                                                                                       (Space.hom (Flag.space C) q59) (fun i => Flag.instLawSpace) (fun i x => instLawForallHom)
                                                                                                                                       (fun i X Y i_1 => both X Y (row i_1) (col i_1) - (both X Y (after (row i_1)) (col i_1) + both X Y
                                                                                                                                       (row i_1) (after (col i_1)) - both X Y (after (row i_1)) (after (col i_1)))) q61 :))

variable {X Y : V.Flag}

theorem portion_eq (hx : X.On (grid G)) (hy : Y.On (grid G)) (i : Tile) :
    (Flag.Rect.frame hx hy).mass i / V.dim = portion X Y i := by
  rw [frame_mass]
  change ((_ : V.Sub).dim - ((X.cut (row i) ⊓ Y.cut (col i)) ⊓
    (X.after (row i) ⊔ Y.after (col i))).dim) / _ = _
  rw [corner _ _ _ _ Flag.after_le_cut Flag.after_le_cut,hx.after,hy.after,
    sub_div,sub_div,add_div]
  rfl

open Classical in
def priceTag (G : Scale) (b : Bit) (a : Key) (i : Tile) :=
  let x := G.res (row i)
  let y := G.res (col i)
  ((if b = off then max (x + sound G a) y else x) - y)^2

theorem row_mod (i : Tile) : receipt.Mod (row i) :=
  Grain.weight_mod _
theorem col_mod (i : Tile) : receipt.Mod (col i) :=
  Grain.weight_mod _

open Classical in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_priceTag : Legal (priceTag G) := by
  change Legal (fun b a i =>
    let x := G.res' (row i) (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Slack 600000000
                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                                   (Tropic.Step.of_zero q4 q5 true q2)
                                 let q8 := Scale.v receipt
                                 let q9 := Tropic.Step.one q4
                                 have q10 := Tropic.Step.cmp_link q4 q8 q5 q9 (@tall _ instBigReceipt) q7
                                 let q11 := Tropic.Step.cost q4 q5
                                 let q12 := Tropic.Step.cost q4 q8
                                 have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q14 := Tropic.Op.sub q4 2 q8
                                 let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q9) (Tropic.fork q4 2 (fun h => q5) fun h => q12)) (Tropic.fork q4 5
                                   (Tropic.fork q4 4 (fun h => q8) fun h => row i) (Tropic.fork q4 6 (fun h => 2) fun h => q14)) }
                                 have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl)
                                 have q17 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q16)
                                 let q19 := Tropic.Step.two q4
                                 have q22 := fun (q20 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q20)
                                 have q30 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _ (@Tropic.spot_intro q4 q15 6 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) 1 2
                                   (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q15 q14 _ (@Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 4 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 6 _ 11 rfl rfl)
                                   (@Tropic.Op.subRow q4 _ q8)))
                                 have q32 := @Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 2 q8) (Scale.two_le (SlackS 600000000))
                                 have q33 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) q32
                                 have q36 := fun (q29 : ¬Tropic.Promo q4 true q9 q8) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 4 q8 11 rfl rfl) q29 :); have q34 := (Tropic.Lin.plus q4 q15 true q9
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q33 :);
                                   (Tropic.Lin.finish q4 q15 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot
                                      (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
                                      (Tropic.Lin.plus _ _ _ _ _ q30 _ q34) 1 (@Tropic.checked q4 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                 have q37 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q36)
                                 have q38 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (@tall _ qi1) q7 (Tropic.Mag.rootMark q4 (Scale.v G))
                                 have q42 := fun (q40 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q40)
                                 have q58 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
                                 have q60 := fun (q1 : ¬Scale.Mod G (row i)) => have q27 := (fun (q18 : Tropic.Cmp q4 q19 q12 q9) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) q18 q22 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q24 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) _
                                   (Tropic.Mag.plus _ _ _ _ q17 _ q23) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 (row i) 11 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (row_mod i) (Tropic.Step.cmp_z q4 (Scale.v G) (row i) q9 q1) q24 :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q15 5 (row i) 11 rfl rfl) q1 q10 _ q25 (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Mag.weak q4 q15 (Scale.v G) q19 q12
                                   (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q4 q15 4 q8 11 rfl rfl) (Tropic.Step.cost_ub _ _ q27) q22
                                   (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q50 := (fun (q39 : Tropic.Cmp q4 q19 q11 q9) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) q39 q42 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _
                                   (Tropic.Mag.plus _ _ _ _ q17 _ q43) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 4 q8 11 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q19 _ _ q37 q10) q44 :); have q46 := (Tropic.Mag.plus _ _ _ _ q17 _
                                   (Tropic.Mag.plus _ _ _ _ q28 _ q45) :); have q47 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) _ q46 (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                                   have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 (row i) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (row_mod i) (Tropic.Step.cmp_z q4 (Scale.v G) (row i) q9 q1) q47 :);
                                   have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 (row i) 11 rfl rfl) q1 q10 _ q48 (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Mag.weak q4 q15 (Scale.v G) q19 q11 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 11 2))
                                   (Tropic.spot_intro q4 q15 2 q5 11 rfl rfl) (Tropic.Step.cost_ub _ _ q50) q42 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q52 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q38 _ q51) :);
                                   have q53 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ q52 (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q4 q15 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q19 _ _ q37 q10) q53 :);
                                   have q55 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q28 _ q54) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ q55
                                   (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 (row i) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (row_mod i)
                                   (Tropic.Step.cmp_z q4 (Scale.v G) (row i) q9 q1) q56 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5
                                   (row i) 11 rfl rfl) q1 q10 _ q57 q58 :); (Tropic.Mag.finish _ _ q59 :)
                                 exact byContradiction q60))
    let y := G.res' (col i) (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Slack 600000000
                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Slack_growth _))
                                   (Tropic.Step.of_zero q4 q5 true q2)
                                 let q8 := Scale.v receipt
                                 let q9 := Tropic.Step.one q4
                                 have q10 := Tropic.Step.cmp_link q4 q8 q5 q9 (@tall _ instBigReceipt) q7
                                 let q11 := Tropic.Step.cost q4 q5
                                 let q12 := Tropic.Step.cost q4 q8
                                 have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q14 := Tropic.Op.sub q4 2 q8
                                 let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q11) fun h => q9) (Tropic.fork q4 2 (fun h => q5) fun h => q12)) (Tropic.fork q4 5
                                   (Tropic.fork q4 4 (fun h => q8) fun h => col i) (Tropic.fork q4 6 (fun h => 2) fun h => q14)) }
                                 have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl)
                                 have q17 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q16)
                                 let q19 := Tropic.Step.two q4
                                 have q22 := fun (q20 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q20)
                                 have q30 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _ (@Tropic.spot_intro q4 q15 6 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) 1 2
                                   (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q15 q14 _ (@Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 4 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 6 _ 11 rfl rfl)
                                   (@Tropic.Op.subRow q4 _ q8)))
                                 have q32 := @Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 2 q8) (Scale.two_le (SlackS 600000000))
                                 have q33 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q15 7 q14 11 rfl rfl) q32
                                 have q36 := fun (q29 : ¬Tropic.Promo q4 true q9 q8) => have q31 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 4 q8 11 rfl rfl) q29 :); have q34 := (Tropic.Lin.plus q4 q15 true q9
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) q33 :);
                                   (Tropic.Lin.finish q4 q15 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                      (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot
                                      (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
                                      (Tropic.Lin.plus _ _ _ _ _ q30 _ q34) 1 (@Tropic.checked q4 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                 have q37 := Tropic.Step.promo_cmp _ _ _ _ (byContradiction q36)
                                 have q38 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (@tall _ qi1) q7 (Tropic.Mag.rootMark q4 (Scale.v G))
                                 have q42 := fun (q40 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q40)
                                 have q58 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
                                 have q60 := fun (q1 : ¬Scale.Mod G (col i)) => have q27 := (fun (q18 : Tropic.Cmp q4 q19 q12 q9) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) q18 q22 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q24 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) _
                                   (Tropic.Mag.plus _ _ _ _ q17 _ q23) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 (col i) 11 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (col_mod i) (Tropic.Step.cmp_z q4 (Scale.v G) (col i) q9 q1) q24 :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q15 5 (col i) 11 rfl rfl) q1 q10 _ q25 (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :) :); have q28 := (Tropic.Mag.weak q4 q15 (Scale.v G) q19 q12
                                   (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q4 q15 4 q8 11 rfl rfl) (Tropic.Step.cost_ub _ _ q27) q22
                                   (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q50 := (fun (q39 : Tropic.Cmp q4 q19 q11 q9) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) q39 q42 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _
                                   (Tropic.Mag.plus _ _ _ _ q17 _ q43) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 4 q8 11 rfl rfl) _ _
                                   (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q19 _ _ q37 q10) q44 :); have q46 := (Tropic.Mag.plus _ _ _ _ q17 _
                                   (Tropic.Mag.plus _ _ _ _ q28 _ q45) :); have q47 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) _ q46 (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                                   have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 (col i) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (col_mod i) (Tropic.Step.cmp_z q4 (Scale.v G) (col i) q9 q1) q47 :);
                                   have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5 (col i) 11 rfl rfl) q1 q10 _ q48 (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Mag.weak q4 q15 (Scale.v G) q19 q11 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 11 2))
                                   (Tropic.spot_intro q4 q15 2 q5 11 rfl rfl) (Tropic.Step.cost_ub _ _ q50) q42 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q52 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q38 _ q51) :);
                                   have q53 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ q52 (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q4 q15 4 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q19 _ _ q37 q10) q53 :);
                                   have q55 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q28 _ q54) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ q55
                                   (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 (col i) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (col_mod i)
                                   (Tropic.Step.cmp_z q4 (Scale.v G) (col i) q9 q1) q56 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 5
                                   (col i) 11 rfl rfl) q1 q10 _ q57 q58 :); (Tropic.Mag.finish _ _ q59 :)
                                 exact byContradiction q60))
    ((if b = off then max (x + sound G a) y else x) - y)^2)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q6 := internalSpace Dyn
   let q21 := fixed ℝ
   let q22 := HFinset.pred (grid receipt).points
   let q23 := Grain.index (grid receipt)
   have q25 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop))))
   have q29 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
   have q37 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q38 : Tropic.Kit := { K := NSA.Obj.El q21, field := instFieldHy, order := instLinearOrderHy, strict := q37 }
   let q39 := Slack 600000000
   let q40 := Tropic.Step.zero q38
   have q42 := fun (q36 : Tropic.Good q38 false false q39) => @Iff.mp (0 < q39) (¬Tropic.Good q38 true true q39) (Tropic.Op.ltNot q38 q40 q39) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q38 q39 true q36)
   let q43 := Scale.v receipt
   let q44 := Tropic.Step.one q38
   have q45 := Tropic.Step.cmp_link q38 q43 q39 q44 (@tall _ instBigReceipt) q42
   let q47 := Tropic.Step.cost q38 q39
   let q48 := Tropic.Step.cost q38 q43
   let q49 := Tropic.fork q38 1 (Tropic.fork q38 0 (fun h => q47) fun h => q44) (Tropic.fork q38 2 (fun h => q39) fun h => q48)
   let q50 := fun (h : ℕ) => q43
   have q51 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q52 := Tropic.Op.sub q38 2 q43
   let q53 := Tropic.fork q38 6 (fun h => 2) fun h => q52
   let q57 := Tropic.Step.two q38
   have q60 := fun (q58 : Tropic.Good q38 false false q48) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q58)
   have q73 := @Iff.mp _ (Tropic.Good q38 true true q52) (Tropic.Op.leSub q38 2 q43) (Scale.two_le (SlackS 600000000))
   have q81 := fun (q79 : Tropic.Good q38 false false q47) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q79)
   have q207 := fun (q164 : NSA.Obj.El Tile) => have q167 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row q164) q53) }) 1 q44 11 rfl rfl :);
     have q168 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q167) :); have q170 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h =>
     row q164) q53) }) 3 q48 11 rfl rfl :); have q172 := (Tropic.Mag.ofUnit q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row q164) q53) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1))) q168 :); have q173 := (Tropic.checked q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row q164) q53) }) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) 11 rfl rfl :); have q178 := (Tropic.spot_intro q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row q164) q53) }) 4 q43 11 rfl rfl :); have q181 := (Tropic.Lin.ofZero _ _ true q44 _ (@Tropic.Lin.rzPlus q38 _ _
     (@Tropic.Lin.rscale q38 _ _ _ (@Tropic.spot_intro q38 _ 6 _ 11 rfl rfl) q44 _ q167 1 2 (@Tropic.Op.castRow q38 2)) _ (@Tropic.Lin.radd q38 _ q52 _ (@Tropic.spot_intro q38 _ 7 q52 11 rfl rfl) q43 _ q178 _ _
     (@Tropic.spot_intro q38 _ 6 _ 11 rfl rfl) (@Tropic.Op.subRow q38 _ q43))) :); have q184 := (fun (q180 : ¬Tropic.Promo q38 true q44 q43) => have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
     (@Tropic.Lin.ofNotPromo q38 _ q44 _ q43 _ q178 q180) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (@Tropic.Lin.ofGood q38 _ _ q44 _ q52 _ (@Tropic.spot_intro q38 _ 7 q52 11 rfl rfl) q73) :); (Tropic.Lin.finish q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row q164) q53) }) true q44 true (Tropic.Pack.spot (Nat.pow 11 1)) q167 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot
     (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
     (Tropic.Lin.plus _ _ _ _ _ q181 _ q182) 1 (@Tropic.checked q38 _ _ 11 rfl rfl) (Tropic.Step.pos_one q38) :) :); have q185 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q184) :); have q194 := (Tropic.spot_intro q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row q164) q53) }) 0 q47 11 rfl rfl :); have q195 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5
     (Tropic.fork q38 4 q50 fun h => row q164) q53) }) 2 q39 11 rfl rfl :); have q202 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row q164) q53) }) 5
     (row q164) 11 rfl rfl :); have q204 := (Tropic.checked q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row q164) q53) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl :); have q206 := (fun (q165 : ¬Scale.Mod G
     (row q164)) => have q166 := (Tropic.Step.cmp_z q38 (Scale.v G) (row q164) q44 q165 :); have q177 := (fun (q169 : Tropic.Cmp q38 q57 q48 q44) => have q171 := (Tropic.Mag.weak _ _ _ _ _ _ q170 _ _ q167 q169 q60 (Tropic.Mag.twoMark q38
     (Scale.v G)) :); have q174 := (Tropic.Mag.forceMark _ _ _ _ _ q170 _ (Tropic.Mag.plus _ _ _ _ q172 _ q171) q173 :); have q175 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) _ _ q167
     (row_mod q164) q166 q174 :); have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ q167 _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) q165 q45 _ q175 (@Tropic.checked q38 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q176 :) :);
     have q179 := (Tropic.Mag.weak _ _ _ q57 _ _ q170 _ _ q178 (Tropic.Step.cost_ub _ _ q177) q60 (Tropic.Mag.twoMark q38 (Scale.v G)) :); have q193 := (fun (q186 : Tropic.Cmp q38 q57 q47 q44) => have q187 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) _ (@Tropic.Mag.plus q38 _ _ _ q172 _ (@Tropic.Mag.weak q38 _ _ q57 q47 _ (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) q44 _ q167 q186 q81 (Tropic.Mag.twoMark q38 (Scale.v G))))
     (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q188 := (Tropic.Mag.weak _ _ _ _ _ _ q178 _ _ q167 (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q185 q45) q187 :); have q189 := (Tropic.Mag.plus _ _ _ _ q172 _
     (Tropic.Mag.plus _ _ _ _ q179 _ q188) :); have q190 := (Tropic.Mag.forceMark _ _ _ _ _ q170 _ q189 (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) _ _ q167
     (row_mod q164) q166 q190 :); have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _ q167 _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) q165 q45 _ q191 (@Tropic.checked q38 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q192 :) :);
     have q196 := (Tropic.Mag.weak _ _ _ q57 _ _ q194 _ _ q195 (Tropic.Step.cost_ub _ _ q193) q81 (Tropic.Mag.twoMark q38 (Scale.v G)) :); have q197 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q38 _ _ _ q39 _
     (@Tropic.spot_intro q38 _ 2 q39 11 rfl rfl) q44 _ q167 (@tall G qi1) q42 (@Tropic.Mag.rootMark q38 _)) _ q196 :); have q198 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q172 _ q197) (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q199 := (Tropic.Mag.weak _ _ _ _ _ _ q178 _ _ q167 (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q185 q45) q198 :);
     have q200 := (Tropic.Mag.plus _ _ _ _ q179 _ q199 :); have q201 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q38 _ 3 q48 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q172 _ q200) (@Tropic.checked q38 _ _ 11 rfl rfl) :);
     have q203 := (Tropic.Mag.weak _ _ _ _ _ _ q202 _ _ q167 (row_mod q164) q166 q201 :); have q205 := (Tropic.Mag.forceOut _ _ _ _ _ _ q167 _ _ q202 q165 q45 _ q203 q204 :); (Tropic.Mag.finish _ _ q205 :) :); (byContradiction q206 :)
   have q251 := fun (q208 : NSA.Obj.El Tile) => have q211 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col q208) q53) }) 1 q44 11 rfl rfl :);
     have q212 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q211) :); have q214 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h =>
     col q208) q53) }) 3 q48 11 rfl rfl :); have q216 := (Tropic.Mag.ofUnit q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col q208) q53) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1))) q212 :); have q217 := (Tropic.checked q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col q208) q53) }) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) 11 rfl rfl :); have q222 := (Tropic.spot_intro q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col q208) q53) }) 4 q43 11 rfl rfl :); have q225 := (Tropic.Lin.ofZero _ _ true q44 _ (@Tropic.Lin.rzPlus q38 _ _
     (@Tropic.Lin.rscale q38 _ _ _ (@Tropic.spot_intro q38 _ 6 _ 11 rfl rfl) q44 _ q211 1 2 (@Tropic.Op.castRow q38 2)) _ (@Tropic.Lin.radd q38 _ q52 _ (@Tropic.spot_intro q38 _ 7 q52 11 rfl rfl) q43 _ q222 _ _
     (@Tropic.spot_intro q38 _ 6 _ 11 rfl rfl) (@Tropic.Op.subRow q38 _ q43))) :); have q228 := (fun (q224 : ¬Tropic.Promo q38 true q44 q43) => have q226 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
     (@Tropic.Lin.ofNotPromo q38 _ q44 _ q43 _ q222 q224) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (@Tropic.Lin.ofGood q38 _ _ q44 _ q52 _ (@Tropic.spot_intro q38 _ 7 q52 11 rfl rfl) q73) :); (Tropic.Lin.finish q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col q208) q53) }) true q44 true (Tropic.Pack.spot (Nat.pow 11 1)) q211 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot
     (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
     (Tropic.Lin.plus _ _ _ _ _ q225 _ q226) 1 (@Tropic.checked q38 _ _ 11 rfl rfl) (Tropic.Step.pos_one q38) :) :); have q229 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q228) :); have q238 := (Tropic.spot_intro q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col q208) q53) }) 0 q47 11 rfl rfl :); have q239 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5
     (Tropic.fork q38 4 q50 fun h => col q208) q53) }) 2 q39 11 rfl rfl :); have q246 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col q208) q53) }) 5
     (col q208) 11 rfl rfl :); have q248 := (Tropic.checked q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col q208) q53) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl :); have q250 := (fun (q209 : ¬Scale.Mod G
     (col q208)) => have q210 := (Tropic.Step.cmp_z q38 (Scale.v G) (col q208) q44 q209 :); have q221 := (fun (q213 : Tropic.Cmp q38 q57 q48 q44) => have q215 := (Tropic.Mag.weak _ _ _ _ _ _ q214 _ _ q211 q213 q60 (Tropic.Mag.twoMark q38
     (Scale.v G)) :); have q218 := (Tropic.Mag.forceMark _ _ _ _ _ q214 _ (Tropic.Mag.plus _ _ _ _ q216 _ q215) q217 :); have q219 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) _ _ q211
     (col_mod q208) q210 q218 :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _ q211 _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) q209 q45 _ q219 (@Tropic.checked q38 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q220 :) :);
     have q223 := (Tropic.Mag.weak _ _ _ q57 _ _ q214 _ _ q222 (Tropic.Step.cost_ub _ _ q221) q60 (Tropic.Mag.twoMark q38 (Scale.v G)) :); have q237 := (fun (q230 : Tropic.Cmp q38 q57 q47 q44) => have q231 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) _ (@Tropic.Mag.plus q38 _ _ _ q216 _ (@Tropic.Mag.weak q38 _ _ q57 q47 _ (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) q44 _ q211 q230 q81 (Tropic.Mag.twoMark q38 (Scale.v G))))
     (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q232 := (Tropic.Mag.weak _ _ _ _ _ _ q222 _ _ q211 (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q229 q45) q231 :); have q233 := (Tropic.Mag.plus _ _ _ _ q216 _
     (Tropic.Mag.plus _ _ _ _ q223 _ q232) :); have q234 := (Tropic.Mag.forceMark _ _ _ _ _ q214 _ q233 (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q235 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) _ _ q211
     (col_mod q208) q210 q234 :); have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _ q211 _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) q209 q45 _ q235 (@Tropic.checked q38 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q236 :) :);
     have q240 := (Tropic.Mag.weak _ _ _ q57 _ _ q238 _ _ q239 (Tropic.Step.cost_ub _ _ q237) q81 (Tropic.Mag.twoMark q38 (Scale.v G)) :); have q241 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q38 _ _ _ q39 _
     (@Tropic.spot_intro q38 _ 2 q39 11 rfl rfl) q44 _ q211 (@tall G qi1) q42 (@Tropic.Mag.rootMark q38 _)) _ q240 :); have q242 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q216 _ q241) (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q243 := (Tropic.Mag.weak _ _ _ _ _ _ q222 _ _ q211 (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q229 q45) q242 :);
     have q244 := (Tropic.Mag.plus _ _ _ _ q223 _ q243 :); have q245 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q38 _ 3 q48 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q216 _ q244) (@Tropic.checked q38 _ _ 11 rfl rfl) :);
     have q247 := (Tropic.Mag.weak _ _ _ _ _ _ q246 _ _ q211 (col_mod q208) q210 q245 :); have q249 := (Tropic.Mag.forceOut _ _ _ _ _ _ q211 _ _ q246 q209 q45 _ q247 q248 :); (Tropic.Mag.finish _ _ q249 :) :); (byContradiction q250 :)
   let q254 := Space.hom q6 (Space.witness q6)
   exact fun (q1 : Probe) => have q256 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El Bit) (q5 : Plot q4) => have q253 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj))
     (q9 : NSA.Obj.El q7.obj → NSA.Obj.El Key) (q10 : Plot q9) => have q163 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El Tile) (q14 : Plot q13) => have q15 := (@legal_auto _ _ _
     (NSA.instAllLegalEl (GermKit.U.standard Type)) Bit q11 :); have q16 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :);
     have q18 := (Plot.app (Plot.app (legal_internal_eq q11) q15) (Plot.app (Plot.asLegal q5 q11) q17) :); have q19 := (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) off q11 :); have q24 := (fun (q20 : NSA.Obj.El q11.obj) =>
     @ival._proof_1 q21 q22 (ifst (q13 q20)) :); have q26 := (@legal_auto _ _ _ q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred q21) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
     (GermKit.U.standard Type) Transfer.Prog.empty q21) q22) q11 :); have q28 := (fun (q27 : NSA.Obj.El q11.obj) => @ifst._proof_1 q23 Pitch (q13 q27) :); have q30 := (@legal_auto _ _ _ q29 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
     (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q23) Pitch) q11 :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q30 q14 :);
     have q32 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub q22) _ (fun i => ifst (q13 i)) q26 (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q31) :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' G q11)
     (fun i => row (q13 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q32) :); have q103 := (fun (q34 : NSA.Obj.El q11.obj) => have q54 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5
     (Tropic.fork q38 4 q50 fun h => row (q13 q34)) q53) }) 1 q44 11 rfl rfl :); have q55 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q54) :); have q62 := (Tropic.Mag.ofUnit q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row (q13 q34)) q53) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q55 :); have q67 := (Tropic.spot_intro q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row (q13 q34)) q53) }) 3 q48 11 rfl rfl :); have q68 := (Tropic.spot_intro q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row (q13 q34)) q53) }) 4 q43 11 rfl rfl :); have q71 := (Tropic.Lin.ofZero _ _ true q44 _ (@Tropic.Lin.rzPlus q38 _ _
     (@Tropic.Lin.rscale q38 _ _ _ (@Tropic.spot_intro q38 _ 6 _ 11 rfl rfl) q44 _ q54 1 2 (@Tropic.Op.castRow q38 2)) _ (@Tropic.Lin.radd q38 _ q52 _ (@Tropic.spot_intro q38 _ 7 q52 11 rfl rfl) q43 _ q68 _ _
     (@Tropic.spot_intro q38 _ 6 _ 11 rfl rfl) (@Tropic.Op.subRow q38 _ q43))) :); have q72 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row
     (q13 q34)) q53) }) 7 q52 11 rfl rfl :); have q76 := (fun (q70 : ¬Tropic.Promo q38 true q44 q43) => have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q68 q70)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q44 _ _ _ q72 q73) :); (Tropic.Lin.finish q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row
     (q13 q34)) q53) }) true q44 true (Tropic.Pack.spot (Nat.pow 11 1)) q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q74) 1 (@Tropic.checked q38 _ _ 11 rfl rfl) (Tropic.Step.pos_one q38) :) :); have q77 := (Tropic.Step.promo_cmp _ _ _ _
     (byContradiction q76) :); have q90 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row (q13 q34)) q53) }) 0 q47 11 rfl rfl :); have q91 := (Tropic.spot_intro q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row (q13 q34)) q53) }) 2 q39 11 rfl rfl :); have q98 := (Tropic.spot_intro q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row (q13 q34)) q53) }) 5 (row (q13 q34)) 11 rfl rfl :); have q100 := (Tropic.checked q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => row (q13 q34)) q53) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl :); have q102 := (fun (q35 : ¬Scale.Mod G (row (q13 q34))) => have q46 := (Tropic.Step.cmp_z q38
     (Scale.v G) (row (q13 q34)) q44 q35 :); have q66 := (fun (q56 : Tropic.Cmp q38 q57 q48 q44) => have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q38 _ 3 q48 11 rfl rfl) _ _ q54 q56 q60 (Tropic.Mag.twoMark q38
     (Scale.v G)) :); have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q38 _ 3 q48 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q62 _ q61) (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) _ _ q54 (row_mod (q13 q34)) q46 q63 :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) q35 q45 _ q64 (@Tropic.checked q38 _ _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q65 :) :); have q69 := (Tropic.Mag.weak _ _ _ q57 _ _ q67 _ _ q68 (Tropic.Step.cost_ub _ _ q66) q60 (Tropic.Mag.twoMark q38 (Scale.v G)) :); have q89 := (fun (q78 : Tropic.Cmp q38 q57 q47 q44) =>
     have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) _ _ q54 q78 q81 (Tropic.Mag.twoMark q38 (Scale.v G)) :); have q83 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q62 _ q82) (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q84 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ q54 (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q77 q45) q83 :);
     have q85 := (Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q69 _ q84) :); have q86 := (Tropic.Mag.forceMark _ _ _ _ _ q67 _ q85 (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) _ _ q54 (row_mod (q13 q34)) q46 q86 :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) q35 q45 _ q87 (@Tropic.checked q38 _ _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q88 :) :); have q92 := (Tropic.Mag.weak _ _ _ q57 _ _ q90 _ _ q91 (Tropic.Step.cost_ub _ _ q89) q81 (Tropic.Mag.twoMark q38 (Scale.v G)) :); have q93 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q38 _ _ _ q39 _
     (@Tropic.spot_intro q38 _ 2 q39 11 rfl rfl) q44 _ q54 (@tall G qi1) q42 (@Tropic.Mag.rootMark q38 _)) _ q92 :); have q94 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q62 _ q93) (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q95 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ q54 (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q77 q45) q94 :);
     have q96 := (Tropic.Mag.plus _ _ _ _ q69 _ q95 :); have q97 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q38 _ 3 _ 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q62 _ q96) (@Tropic.checked q38 _ _ 11 rfl rfl) :);
     have q99 := (Tropic.Mag.weak _ _ _ _ _ _ q98 _ _ q54 (row_mod (q13 q34)) q46 q97 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q98 q35 q45 _ q99 q100 :); (Tropic.Mag.finish _ _ q101 :) :); (byContradiction q102 :) :);
     have q104 := (@Plot.app _ _ _ _ _ _ _ _ q33 q103 (plot_proof q103) :); have q105 := (Plot.app (@legal_sound _ qi1 q11) (Plot.app (Plot.asLegal q10 q11) q16) :); have q106 := (Plot.app (Plot.app (@Scale.legal_add G q11) q104) q105 :);
     have q108 := (fun (q107 : NSA.Obj.El q11.obj) => @ival._proof_1 q21 q22 (isnd (q13 q107)) :); have q110 := (fun (q109 : NSA.Obj.El q11.obj) => @isnd._proof_1 Pitch q23 (q13 q109) :); have q111 := (@legal_auto _ _ _ q29
     (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Pitch) q23) q11 :);
     have q112 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q111 q14 :); have q113 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i => ISub q22) _ (fun i => isnd (q13 i)) q26
     (@Transfer.Prog.plot_read _ _ _ _ _ _ q110 q112) :); have q114 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' G q11) (fun i => col (q13 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q108 q113) :); have q158 := (fun
     (q115 : NSA.Obj.El q11.obj) => have q118 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col (q13 q115)) q53) }) 1 q44 11 rfl rfl :);
     have q119 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q118) :); have q121 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col
     (q13 q115)) q53) }) 3 q48 11 rfl rfl :); have q123 := (Tropic.Mag.ofUnit q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col (q13 q115)) q53) }) (Scale.v G) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1))) q119 :); have q124 := (Tropic.checked q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col (q13 q115)) q53) }) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) 11 rfl rfl :);
     have q129 := (Tropic.spot_intro q38 ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col (q13 q115)) q53) }) 4 q43 11 rfl rfl :); have q132 := (Tropic.Lin.ofZero _ _ true q44 _
     (@Tropic.Lin.rzPlus q38 _ _ (@Tropic.Lin.rscale q38 _ _ _ (@Tropic.spot_intro q38 _ 6 _ 11 rfl rfl) q44 _ q118 1 2 (@Tropic.Op.castRow q38 2)) _ (@Tropic.Lin.radd q38 _ q52 _ (@Tropic.spot_intro q38 _ 7 q52 11 rfl rfl) q43 _ q129 _ _
     (@Tropic.spot_intro q38 _ 6 _ 11 rfl rfl) (@Tropic.Op.subRow q38 _ q43))) :); have q135 := (fun (q131 : ¬Tropic.Promo q38 true q44 q43) => have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
     (@Tropic.Lin.ofNotPromo q38 _ q44 _ q43 _ q129 q131) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (@Tropic.Lin.ofGood q38 _ _ q44 _ q52 _ (@Tropic.spot_intro q38 _ 7 q52 11 rfl rfl) q73) :); (Tropic.Lin.finish q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col (q13 q115)) q53) }) true q44 true (Tropic.Pack.spot (Nat.pow 11 1)) q118 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot
     (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
     (Tropic.Lin.plus _ _ _ _ _ q132 _ q133) 1 (@Tropic.checked q38 _ _ 11 rfl rfl) (Tropic.Step.pos_one q38) :) :); have q136 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q135) :); have q145 := (Tropic.spot_intro q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col (q13 q115)) q53) }) 0 q47 11 rfl rfl :); have q146 := (Tropic.spot_intro q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col (q13 q115)) q53) }) 2 q39 11 rfl rfl :); have q153 := (Tropic.spot_intro q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col (q13 q115)) q53) }) 5 (col (q13 q115)) 11 rfl rfl :); have q155 := (Tropic.checked q38
     ({ base := 11, env := Tropic.fork q38 3 q49 (Tropic.fork q38 5 (Tropic.fork q38 4 q50 fun h => col (q13 q115)) q53) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl :); have q157 := (fun (q116 : ¬Scale.Mod G (col (q13 q115))) => have q117 := (Tropic.Step.cmp_z q38
     (Scale.v G) (col (q13 q115)) q44 q116 :); have q128 := (fun (q120 : Tropic.Cmp q38 q57 q48 q44) => have q122 := (Tropic.Mag.weak _ _ _ _ _ _ q121 _ _ q118 q120 q60 (Tropic.Mag.twoMark q38 (Scale.v G)) :);
     have q125 := (Tropic.Mag.forceMark _ _ _ _ _ q121 _ (Tropic.Mag.plus _ _ _ _ q123 _ q122) q124 :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) _ _ q118 (col_mod (q13 q115)) q117 q125 :);
     have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ q118 _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) q116 q45 _ q126 (@Tropic.checked q38 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q127 :) :);
     have q130 := (Tropic.Mag.weak _ _ _ q57 _ _ q121 _ _ q129 (Tropic.Step.cost_ub _ _ q128) q60 (Tropic.Mag.twoMark q38 (Scale.v G)) :); have q144 := (fun (q137 : Tropic.Cmp q38 q57 q47 q44) => have q138 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) _ (@Tropic.Mag.plus q38 _ _ _ q123 _ (@Tropic.Mag.weak q38 _ _ q57 q47 _ (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) q44 _ q118 q137 q81 (Tropic.Mag.twoMark q38 (Scale.v G))))
     (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q139 := (Tropic.Mag.weak _ _ _ _ _ _ q129 _ _ q118 (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q136 q45) q138 :); have q140 := (Tropic.Mag.plus _ _ _ _ q123 _
     (Tropic.Mag.plus _ _ _ _ q130 _ q139) :); have q141 := (Tropic.Mag.forceMark _ _ _ _ _ q121 _ q140 (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q142 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) _ _ q118
     (col_mod (q13 q115)) q117 q141 :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ q118 _ _ (@Tropic.spot_intro q38 _ 5 _ 11 rfl rfl) q116 q45 _ q142 (@Tropic.checked q38 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q143 :) :);
     have q147 := (Tropic.Mag.weak _ _ _ q57 _ _ q145 _ _ q146 (Tropic.Step.cost_ub _ _ q144) q81 (Tropic.Mag.twoMark q38 (Scale.v G)) :); have q148 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q38 _ _ _ q39 _
     (@Tropic.spot_intro q38 _ 2 q39 11 rfl rfl) q44 _ q118 (@tall G qi1) q42 (@Tropic.Mag.rootMark q38 _)) _ q147 :); have q149 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q38 _ 0 q47 11 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q123 _ q148) (@Tropic.checked q38 _ _ 11 rfl rfl) :); have q150 := (Tropic.Mag.weak _ _ _ _ _ _ q129 _ _ q118 (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q57 _ _ q136 q45) q149 :);
     have q151 := (Tropic.Mag.plus _ _ _ _ q130 _ q150 :); have q152 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q38 _ 3 q48 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q123 _ q151) (@Tropic.checked q38 _ _ 11 rfl rfl) :);
     have q154 := (Tropic.Mag.weak _ _ _ _ _ _ q153 _ _ q118 (col_mod (q13 q115)) q117 q152 :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ q118 _ _ q153 q116 q45 _ q154 q155 :); (Tropic.Mag.finish _ _ q156 :) :);
     (byContradiction q157 :) :); have q159 := (@Plot.app _ _ _ _ _ _ _ _ q114 q158 (plot_proof q158) :); have q160 := (Plot.app (Plot.app (@Scale.legal_max G q11) q106) q159 :); have q161 := (Plot.app (@Scale.legal_sub G q11) (plot_ite
     (Plot.app q18 q19) q160 q104) :); (Plot.app (@Scale.legal_pow G 2 q11) (Plot.app q161 q159) :) :); (@plot_fun q7 (fun i => NSA.Obj.El Tile) (fun i x => Scale.R G) q6 (Space.witness q6) (fun i => instLawElInternalSpaceDyn Tile)
     (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => let x := Scale.res' G (row i_1) (q207 i_1); let y := Scale.res' G (col i_1) (q251 i_1); ((if q4 (ieval q8 i) = off then max (x + sound G
     (q9 i)) y else x) - y) ^ 2 :) q163 :) :); (@plot_fun q2 (fun i => NSA.Obj.El Key) (fun i x => NSA.Obj.El Tile → Scale.R G) q6 q254 (fun i => instLawElInternalSpaceDyn Key) (fun i x => instLawForallHom) (fun i a i_1 =>
     let x := Scale.res' G (row i_1) (q207 i_1); let y := Scale.res' G (col i_1) (q251 i_1); ((if q4 i = off then max (x + sound G a) y else x) - y) ^ 2 :) q253 :) :);
     (@plot_fun q1 (fun i => NSA.Obj.El Bit) (fun i x => NSA.Obj.El Key → NSA.Obj.El Tile → Scale.R G) q6 (Space.hom q6 q254) (fun i => instLawElInternalSpaceDyn Bit) (fun i x => instLawForallHom) ((fun i b a i_1 =>
        let x := Scale.res' G (row i_1) (q207 i_1); let y := Scale.res' G (col i_1) (q251 i_1); ((if b = off then max
        (x + sound G a) y else x) - y) ^ 2 : (NSA.Obj.El q1.obj → NSA.Obj.El Bit → NSA.Obj.El Key → NSA.Obj.El Tile → Scale.R G)) :) q256 :))

/-- Apartment calculation of statistic. -/
theorem hear_calc (hx : X.On (grid G)) (hy : Y.On (grid G)) (b a) :
    hear b (sound G a) X Y / V.dim =
      Scale.sum (fun i : Tile => priceTag G b a i * portion X Y i) := by
  let F := Flag.Rect.frame hx hy
  have s : ∀ f : F.index → G.R, Legal f →
      (∀ i : Tile, f i = priceTag G b a i * F.mass i) →
      Scale.sum f / V.dim =
        Scale.sum (fun i : Tile => priceTag G b a i * portion X Y i) := by
    intro f l h
    change Scale.sum (fun i : Tile => f i) / _ = _
    (suffices q0 : ∀ (i : NSA.Obj.El Tile), f i / dim V = priceTag G b a i * portion X Y i from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q4 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Tile) (q3 : Plot q2) => Plot.app (l q1) q3
        have q5 := @legal_fun (NSA.Obj.El Tile) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Tile) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f i) q4
        have q6 := @Scale.instSmallProdObj _ _ _ (@instSmallPitch _ qi1) (@instSmallPitch _ qi1)
        have q7 := @Scale.small_hFinite _ _ q6
        have q8 := @testable_prod _ _ instTestablePitch instTestablePitch
        have q9 := @testable_sub _ (@HFinset.pred Tile (@HFinset.univ Tile q7)) q8
        have q10 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q9
        have q11 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q6)
        have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Tile) Scale.sum (@instSummatorRElReval Tile G (@HMeasure.count Tile (@HFinset.univ Tile q7)) _ _) (fun i => f i) q5
        have q22 := fun (q13 : Probe) (q14 : NSA.Obj.El q13.obj → NSA.Obj.El Tile) (q15 : Plot q14) => have q16 := (Plot.app (@legal_priceTag _ qi1 q13) (@legal_auto _ _ _ (NSA.instAllLegalEl Bit) b q13) :); have q17 := (Plot.app q16
          (@legal_auto _ _ _ (NSA.instAllLegalEl Key) a q13) :); have q18 := (Plot.app (@Scale.legal_mul G q13) (Plot.app q17 q15) :); have q19 := (@legal_auto _ _ _ (@Flag.instAllLegal G k C V) X q13 :); have q20 := (@legal_auto _ _ _
          (@Flag.instAllLegal G k C V) Y q13 :); have q21 := (Plot.app (Plot.app (@legal_portion G k C V q13) q19) q20 :); (Plot.app q18 (Plot.app q21 q15) :)
        have q23 := @legal_fun (NSA.Obj.El Tile) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Tile) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i =>
          priceTag G b a i * portion X Y i) q22
        have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Tile) Scale.sum (@instSummatorRElReval Tile G (@HMeasure.count Tile (@HFinset.univ Tile q7)) _ _) (fun i => priceTag G b a i * portion X Y i) q23
        have q25 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ (@instSupportCount Tile (@HFinset.univ Tile q7))
        have q26 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.div _ (dim V) q12) q24 True.intro q0))
    intro i; rw [h, mul_div_assoc,portion_eq]
  let x := Flag.Rect.left hx hy
  let y := Flag.Rect.right hx hy
  unfold hear
  split
  next h =>
    rw [Flag.tail_eq_val,((x.shift _ _).sup y).d_sq y]
    refine s _ (by exact fun I => plot_fun fun J r x_1 a_1 => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Frame.Code.legal_res (Frame.Code.sup (Frame.Code.shift x
                     (↑(sound G a)) (Scale.R.mod (sound G a))) y) J) a_1)) (Plot.app (Frame.Code.legal_res y J) a_1)))) (Plot.app (Frame.legal_mass (Flag.Rect.frame hx hy) J) a_1)) ?_
    intro i
    simp only [Frame.Code.res_sup,Frame.Code.res_shift,Scale.res_val,priceTag,if_pos h]
    rfl
  next h =>
    rw [x.d_sq y]
    refine s _ (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Frame.Code.legal_res x J) a)) (Plot.app
                     (Frame.Code.legal_res y J) a)))) (Plot.app (Frame.legal_mass (Flag.Rect.frame hx hy) J) a)) ?_
    intro i
    simp only [priceTag,if_neg h]
    rfl

set_option maxHeartbeats 4000000 in
theorem priceTag_eq (b a i) :
    (priceTag G b a i).val =ₐ[receipt.v] (priceTag receipt b a i).val := by
  unfold priceTag sound
  dsimp only
  have sqstable : ∀ (x : G.R) (y : receipt.R), (x.val =ₐ[receipt.v] y.val) →
      ((x^2).val =ₐ[receipt.v] (y^2).val) := by
    intro x y h
    rw [Scale.R.val_pow, Scale.R.val_pow]
    have : receipt.Tiny (x.val^2 - y.val^2) := by rw [sq_sub_sq]; (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := Scale.R.val x + Scale.R.val y
                                                                   let q3 := Scale.R.val x - Scale.R.val y
                                                                   let q4 := q2 * q3
                                                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                   let q9 := Scale.v receipt
                                                                   let q10 := Tropic.Step.one q7
                                                                   let q13 := Slack 600000000
                                                                   have q15 := fun (q12 : Tropic.Good q7 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q7 true true q13) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q13) (@And.left _ _
                                                                     (@Slack_growth _)) (Tropic.Step.of_zero q7 q13 true q12)
                                                                   have q16 := Tropic.Step.cmp_link q7 q9 q13 q10 (@tall _ instBigReceipt) q15
                                                                   let q19 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q3) (Tropic.fork q7 1 (fun h => q10) fun h => q2)) (Tropic.fork q7 3
                                                                     (fun h => q4) (Tropic.fork q7 4 (fun h => Scale.R.val x) fun h => Scale.R.val y)) }
                                                                   have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 1 q10 15 rfl rfl)
                                                                   have q21 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q20)
                                                                   let q26 := Tropic.Step.two q7
                                                                   have q27 := Tropic.spot_intro q7 q19 5 (Scale.R.val y) 15 rfl rfl
                                                                   have q28 := Tropic.spot_intro q7 q19 4 (Scale.R.val x) 15 rfl rfl
                                                                   have q29 := Tropic.Op.subRow q7 (Scale.R.val x) (Scale.R.val y)
                                                                   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q19 0 q3 15 rfl rfl) _ _ q27 _ _ q28 q29
                                                                   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ (@Tropic.Lin.radd q7 q19 _ _ (@Tropic.spot_intro q7 q19 4 _ 15 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q7 q19 5 _ 15 rfl rfl) q2 _ (Tropic.spot_intro q7 q19 2 q2 15 rfl rfl) rfl)) _ q30
                                                                   have q64 := @Iff.mp _ (¬Tropic.Cmp q7 q9 q10 q3) (@Iff.refl _) h
                                                                   have q65 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
                                                                     (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))))) 15 rfl rfl
                                                                   have q67 := fun (q1 : ¬Scale.Tiny receipt q4) => have q11 := (fun (q8 : ¬Tropic.Cmp q7 q9 q10 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q8) :); have q18 := (fun
                                                                     (q5 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q16 (Tropic.Step.prod_right q7 q2 q3 q4 rfl q5) :);
                                                                     have q22 := (Tropic.Mag.plus _ _ _ _ q21 _ (@Tropic.Mag.ofUnit q7 q19 q9 _ (@Tropic.Mag.ofMul q7 q19 q2 _ (@Tropic.spot_intro q7 q19 2 q2 15 rfl rfl) q3 _
                                                                     (@Tropic.spot_intro q7 q19 0 q3 15 rfl rfl) q4 _ (@Tropic.spot_intro q7 q19 3 q4 15 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q9 q10 q4
                                                                     (Classical.byContradiction q11) q16))) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q10 15 rfl rfl) _ _
                                                                     (Tropic.spot_intro q7 q19 3 q4 15 rfl rfl) (Classical.byContradiction q11) q16 (Tropic.Mag.rootMark q7 q9) :); have q24 := (Tropic.Mag.strong _ _ q9 _ _ _
                                                                     (Tropic.spot_intro q7 q19 0 q3 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q10 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q18 :); have q33 := (Tropic.Mag.plus _ _ _ _
                                                                     (@Tropic.Mag.ofUnit q7 q19 q9 _ (@Tropic.Mag.ofMul q7 q19 q2 _ (Tropic.spot_intro q7 q19 2 q2 15 rfl rfl) q3 _ (Tropic.spot_intro q7 q19 0 q3 15 rfl rfl) q4 _
                                                                     (Tropic.spot_intro q7 q19 3 q4 15 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q9 q10 q4 (Classical.byContradiction q11) q16))) _ q23 :); have q36 := (fun
                                                                     (q34 : Tropic.Good q7 false false q2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q11) q16 (Tropic.Step.prod_left q7 q2 q3 q4 rfl q34) :); have q55 := (fun
                                                                     (q32 : Tropic.Cmp q7 q26 q2 (Scale.R.val x)) => have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q2 15 rfl rfl) _ _ q28 q32 q36
                                                                     (Tropic.Mag.twoMark q7 q9) :); have q45 := (fun (q39 : Tropic.Cmp q7 q26 (Scale.R.val x) (Scale.R.val y)) => have q40 := (Tropic.Step.cmp_link _ _ _ _ q39
                                                                     (Tropic.Step.cmp_link _ _ _ _ q32 q36) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ (Tropic.spot_intro q7 q19 1 q10 15 rfl rfl) (@Scale.R.mod receipt y) q40
                                                                     (Tropic.Mag.rootMark q7 q9) :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q7 q19 q9 _ q37 _ (@Tropic.Mag.weak q7 q19 q9 q26 _ _ q28 _ _ q27 q39
                                                                     (Tropic.Step.cmp_link _ _ _ _ q32 q36) (Tropic.Mag.twoMark q7 q9))) :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q33) _ q42 :);
                                                                     have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q3 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q10 15 rfl rfl) (@Iff.mp _ _
                                                                     (@Iff.refl _) h) q18 _ q43 (@Tropic.checked q7 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q50 := (fun (q38 : ¬Tropic.Cmp q7 q26 (Scale.R.val x) q3) =>
                                                                     have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q19 0 q3 15 rfl rfl) q38 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                     (Nat.pow 15 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q27 q45) (Tropic.Pack.spot (Nat.pow 15 0)) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _
                                                                     (@Tropic.Lin.ofZero q7 q19 _ _ _ (@Tropic.Lin.rzNeg q7 q19 _ q30)) _ q47 :); (Tropic.Lin.finish q7 q19 false (Scale.R.val x) false (Tropic.Pack.spot (Nat.pow 15 4)) q28
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 0)))) q48 0 (@Tropic.checked q7 q19 _ 15 rfl rfl)
                                                                     (Tropic.Step.cmp_link _ _ _ _ q32 q36) :) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q7 q19 0 q3 15 rfl rfl) (Classical.byContradiction q50)
                                                                     (Tropic.Step.cmp_link _ _ _ _ q32 q36) (Tropic.Mag.twoMark q7 q9) :); have q52 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q37 _ q51) :);
                                                                     have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q33) _ q52 :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (Tropic.spot_intro q7 q19 0 q3 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q10 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q18 _ q53
                                                                     (@Tropic.checked q7 q19 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4))
                                                                     (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q55) 2 :); have q61 := (fun (q25 : ¬Tropic.Cmp q7 q26 q2 q3) => have q57 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                     (Tropic.spot_intro q7 q19 0 q3 15 rfl rfl) q25 :); have q58 := (Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q57 :);
                                                                     have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q31) _ q58 :); (Tropic.Lin.finish q7 q19 false q2 false (Tropic.Pack.spot (Nat.pow 15 2))
                                                                     (Tropic.spot_intro q7 q19 2 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                                                     (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                                     (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 2)
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q59 0 (@Tropic.checked q7 q19 _ 15 rfl rfl) q36 :) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q7 q19 2 q2 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q3 15 rfl rfl) (Classical.byContradiction q61) q36 (Tropic.Mag.twoMark q7 q9) :);
                                                                     have q63 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q24 _ q62) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (Tropic.spot_intro q7 q19 0 q3 15 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q10 15 rfl rfl) q64 q18 _ (Tropic.Mag.plus _ _ _ _ q22 _ q63) q65 :);
                                                                     (Tropic.Mag.finish _ _ q66 :)
                                                                   exact Classical.byContradiction q67)
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := fun (q1 : ¬AlmostEq (Scale.v receipt) (Scale.R.val x ^ 2) (Scale.R.val y ^ 2)) => q1 (@Iff.mpr _ _ (@Iff.refl _) (@Iff.mp _ _ (@Iff.refl _) this))
     exact Classical.byContradiction q3)
  split <;> apply sqstable <;> (first
                                | (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 _
                                   let q2 := Scale.v receipt
                                   let q3 := Scale.res G (row i)
                                   let q4 := note a
                                   let q5 := Scale.res G q4
                                   let q6 := Scale.R.val (max (q3 + q5) (Scale.res G (col i)) - Scale.res G (col i))
                                   let q7 := Scale.res receipt q4
                                   let q8 := Scale.res receipt (row i) + q7
                                   let q9 := Scale.R.val (max q8 (Scale.res receipt (col i)) - Scale.res receipt (col i))
                                   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                   let q13 := Tropic.Step.one q12
                                   let q15 := Slack 600000000
                                   let q16 := Tropic.Step.zero q12
                                   have q18 := fun (q14 : Tropic.Good q12 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q12 true true q15) (Tropic.Op.ltNot q12 q16 q15) (@And.left _ _ (@Slack_growth _))
                                     (Tropic.Step.of_zero q12 q15 true q14)
                                   have q19 := Tropic.Step.cmp_link q12 q2 q15 q13 (@tall _ instBigReceipt) q18
                                   let q20 := Tropic.Step.cost q12 q2
                                   let q21 := Scale.R.val q3
                                   let q22 := row i - q21
                                   let q23 := q6 - q9
                                   let q24 := Scale.R.val (Scale.res receipt (col i))
                                   let q25 := max (Scale.R.val q8) q24
                                   let q26 := Tropic.Op.sub q12 q25 q24
                                   have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q28 := Tropic.Op.sub q12 2 q2
                                   let q29 := Scale.R.val q5
                                   let q30 := q21 + q29
                                   let q31 := Scale.R.val (Scale.res G (col i))
                                   let q32 := max (Scale.R.val (q3 + q5)) q31
                                   let q33 := Tropic.Op.sub q12 q32 q30
                                   let q34 := Tropic.Op.sub q12 q32 q31
                                   let q35 := Scale.R.val (Scale.res receipt (row i))
                                   let q36 := Scale.R.val q7
                                   let q37 := q35 + q36
                                   let q38 := Tropic.Op.sub q12 q25 q37
                                   let q39 := q4 - q29
                                   let q40 := col i - q31
                                   let q41 := row i - q35
                                   let q42 := q4 - q36
                                   let q43 := col i - q24
                                   let q44 := Q 502950000
                                   let q45 := Q 509999999
                                   let q46 := Tropic.Op.sub q12 |q4| q44
                                   let q47 := Tropic.Op.neg q12 q4
                                   let q48 : (Tropic.Basis q12) := { base := 49, env := Tropic.fork q12 19 (Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => Tropic.Step.cost q12 q15) fun h => q13)
                                                                       (Tropic.fork q12 2 (fun h => q15) (Tropic.fork q12 3 (fun h => q20) fun h => q2))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => q22) fun h => q23) (Tropic.fork q12 7
                                                                       (fun h => q26) (Tropic.fork q12 8 (fun h => 2) fun h => q28)))) (Tropic.fork q12 14 (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => row i) fun h => q21)
                                                                       (Tropic.fork q12 12 (fun h => q29) (Tropic.fork q12 13 (fun h => q30) fun h => q33))) (Tropic.fork q12 16 (Tropic.fork q12 15 (fun h => q32) fun h => q34)
                                                                       (Tropic.fork q12 17 (fun h => q31) (Tropic.fork q12 18 (fun h => q35) fun h => q36))))) (Tropic.fork q12 29 (Tropic.fork q12 24 (Tropic.fork q12 21 (Tropic.fork q12 20
                                     (fun h => q37) fun h => q38) (Tropic.fork q12 22 (fun h => q25) (Tropic.fork q12 23 (fun h => q24) fun h => q39))) (Tropic.fork q12 26 (Tropic.fork q12 25 (fun h => q4) fun h => q40) (Tropic.fork q12 27
                                     (fun h => col i) (Tropic.fork q12 28 (fun h => q41) fun h => q42)))) (Tropic.fork q12 34 (Tropic.fork q12 31 (Tropic.fork q12 30 (fun h => q43) fun h => Tropic.Step.cost q12 q44) (Tropic.fork q12 32
                                     (fun h => q44) (Tropic.fork q12 33 (fun h => q45) fun h => Tropic.Step.cost q12 q45))) (Tropic.fork q12 37 (Tropic.fork q12 35 (fun h => Tropic.Op.sub q12 |q4| q4) (Tropic.fork q12 36 (fun h => |q4|)
                                     fun h => q46)) (Tropic.fork q12 38 (fun h => q47) (Tropic.fork q12 39 (fun h => q16) fun h => Tropic.Op.sub q12 |q4| q47))))) }
                                   have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl)
                                   have q50 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q49)
                                   let q52 := Tropic.Step.two q12
                                   have q54 := @Iff.mp _ (¬Tropic.Cmp q12 q45 q15 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                   have q55 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.negUnit _ _ _ q49)
                                   have q60 := Tropic.Mag.ofUnit _ _ q45 _ q49
                                   have q62 := fun (q53 : Tropic.Cmp q12 q52 (Tropic.Step.cost q12 q15) q13) => have q56 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.weak q12 q48 q45 q52 _ _
                                     (@Tropic.spot_intro q12 q48 0 _ 49 rfl rfl) q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q53 (@Tropic.Step.cmp_link q12 q52 q15 _ (@Tropic.Step.cost_lb q12 q15) q18)
                                     (@Tropic.Mag.twoMark q12 q45)) :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 q48 0 _ 49 rfl rfl) _ q56 (@Tropic.checked q12 q48 _ 49 rfl rfl) :);
                                     have q58 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q48 0 _ 49 rfl rfl) q57 :); have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.weak q12 q48 q45 q52 q15 _
                                     (Tropic.spot_intro q12 q48 2 q15 49 rfl rfl) _ _ (@Tropic.spot_intro q12 q48 0 _ 49 rfl rfl) (@Tropic.Step.cost_lb q12 q15) q18 (@Tropic.Mag.twoMark q12 q45)) :);
                                     have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 2 q15 49 rfl rfl) q54 q19 _ (Tropic.Mag.plus _ _ _ _ q60 _ q59)
                                     (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :)
                                   have q63 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q49)
                                   have q66 := fun (q64 : Tropic.Good q12 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q64)
                                   have q75 := fun (q51 : Tropic.Cmp q12 q52 q20 q13) => have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q48 3 q20 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q51 q66
                                     (Tropic.Mag.rootMark q12 q52) :); have q68 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q12 q48 3 q20 49 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q63 _ q67) (@Tropic.checked q12 q48 _ 49 rfl rfl) :);
                                     have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q48 2 q15 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (@tall _ instBigReceipt) q18 q68 :);
                                     have q70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q48 q52 q52 _ _ (@Tropic.spot_intro q12 q48 0 _ 49 rfl rfl) q15 _ (Tropic.spot_intro q12 q48 2 q15 49 rfl rfl)
                                     (@Tropic.Step.cost_ub q12 q15 q62) (@Tropic.Step.cmp_link q12 q52 q15 _ (@Tropic.Step.cost_lb q12 q15) q18) (@Tropic.Mag.rootMark q12 q52)) _ q69 :); have q71 := (Tropic.Mag.forceMark _ _ _ _ _
                                     (@Tropic.spot_intro q12 q48 0 _ 49 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q63 _ q70) (@Tropic.checked q12 q48 _ 49 rfl rfl) :); have q72 := (Tropic.Mag.marked _ _ _ _ _
                                     (@Tropic.spot_intro q12 q48 0 _ 49 rfl rfl) q71 :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q49) _ q72 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) _ _ (@Tropic.spot_intro q12 q48 0 _ 49 rfl rfl) q62 q19 _ q73 (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :)
                                   have q76 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q12 q48 3 q20 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 4 q2 49 rfl rfl) (Tropic.Step.cost_ub _ _ q75) q66 (Tropic.Mag.twoMark q12 (Scale.v G))
                                   have q78 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q12 q48 _ (@Tropic.Lin.rscale q12 q48 _ _ (@Tropic.spot_intro q12 q48 8 _ 49 rfl rfl) q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) 1 2
                                     (@Tropic.Op.castRow q12 2)) _ (@Tropic.Lin.radd q12 q48 q28 _ (@Tropic.spot_intro q12 q48 9 q28 49 rfl rfl) q2 _ (Tropic.spot_intro q12 q48 4 q2 49 rfl rfl) _ _
                                     (@Tropic.spot_intro q12 q48 8 _ 49 rfl rfl) (@Tropic.Op.subRow q12 _ q2)))
                                   have q80 := @Iff.mp _ (Tropic.Good q12 true true q28) (Tropic.Op.leSub q12 2 q2) (Scale.two_le (SlackS 600000000))
                                   have q81 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q12 q48 9 q28 49 rfl rfl) q80
                                   have q84 := fun (q77 : ¬Tropic.Promo q12 true q13 q2) => have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q48 4 q2 49 rfl rfl) q77 :); have q82 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))) q81 :);
                                     (Tropic.Lin.finish q12 q48 true q13 true (Tropic.Pack.spot (Nat.pow 49 1)) (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 49 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.spot
                                        (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))))
                                        (Tropic.Lin.plus _ _ _ _ _ q78 _ q82) 1 (@Tropic.checked q12 q48 _ 49 rfl rfl) (Tropic.Step.pos_one q12) :)
                                   have q85 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84)
                                   have q86 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q48 2 q15 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (@tall _ qi1) q18 (Tropic.Mag.rootMark q12 (Scale.v G))
                                   have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q48 _ q52 _ _ (@Tropic.spot_intro q12 q48 0 _ 49 rfl rfl) q15 _ (Tropic.spot_intro q12 q48 2 q15 49 rfl rfl) (@Tropic.Step.cost_ub q12 q15 q62)
                                     (@Tropic.Step.cmp_link q12 q52 q15 _ (@Tropic.Step.cost_lb q12 q15) q18) (Tropic.Mag.twoMark q12 (Scale.v G))) _ q86
                                   have q88 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 q48 0 _ 49 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q50 _ q87) (@Tropic.checked q12 q48 _ 49 rfl rfl)
                                   have q89 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q48 4 q2 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (@And.left _ _ (@SlackS_cmp _))
                                     (Tropic.Step.cmp_link _ q52 _ _ q85 q19) q88
                                   have q90 := Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q76 _ q89)
                                   have q91 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q12 _ 3 _ 49 rfl rfl) _ q90 (@Tropic.checked q12 q48 _ 49 rfl rfl)
                                   have q94 := fun (q10 : ¬Tropic.Cmp q12 (Scale.v G) (row i) q13) => have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q48 10 (row i) 49 rfl rfl) _ _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (row_mod i) (Tropic.Step.cmp_z _ _ _ _ q10) q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 1 q13 49 rfl rfl) _ _
                                     (@Tropic.spot_intro q12 _ 10 _ 49 rfl rfl) q10 q19 _ q92 (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :)
                                   have q95 := Tropic.Op.impApp _ _ (@Scale.res_approx G (row i)) (Classical.byContradiction q94)
                                   have q96 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q22) (@Iff.refl _) q95
                                   have q98 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 17 q31 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 15 q32 49 rfl rfl)
                                     (Tropic.Op.subRow q12 q32 q31)
                                   have q99 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q48 _ (@Tropic.Lin.radd q12 q48 q33 _ (@Tropic.spot_intro q12 q48 14 q33 49 rfl rfl) q30 _ (@Tropic.spot_intro q12 q48 13 q30 49 rfl rfl) q32 _
                                     (@Tropic.spot_intro q12 q48 15 q32 49 rfl rfl) (@Tropic.Op.subRow q12 q32 q30))) _ q98
                                   have q100 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q48 _ (@Tropic.Lin.radd q12 q48 q21 _ (@Tropic.spot_intro q12 q48 11 q21 49 rfl rfl) q29 _ (@Tropic.spot_intro q12 q48 12 q29 49 rfl rfl) q30 _
                                     (@Tropic.spot_intro q12 q48 13 q30 49 rfl rfl) rfl)) _ q99
                                   have q101 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q48 18 q35 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 19 q36 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 20 q37 49 rfl rfl) rfl
                                   have q102 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q48 21 q38 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 20 q37 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 22 q25 49 rfl rfl)
                                     (Tropic.Op.subRow q12 q25 q37)
                                   have q103 := Tropic.Lin.rzPlus _ _ _ q102 _ (@Tropic.Lin.rzNeg q12 q48 _ (@Tropic.Lin.radd q12 q48 q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q24 _
                                     (@Tropic.spot_intro q12 q48 23 q24 49 rfl rfl) q25 _ (Tropic.spot_intro q12 q48 22 q25 49 rfl rfl) (@Tropic.Op.subRow q12 q25 q24)))
                                   have q104 := Tropic.Lin.rzPlus _ _ _ q100 _ (Tropic.Lin.rzPlus _ _ _ q101 _ q103)
                                   have q105 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q48 5 q22 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 11 q21 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 10 (row i) 49 rfl rfl)
                                     (Tropic.Op.subRow q12 (row i) q21)
                                   have q106 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q48 24 q39 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 12 q29 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl)
                                     (Tropic.Op.subRow q12 q4 q29)
                                   have q107 := Tropic.Lin.rzPlus _ _ _ q106 _ (@Tropic.Lin.rzNeg q12 q48 _ (@Tropic.Lin.radd q12 q48 q40 _ (@Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) q31 _
                                     (Tropic.spot_intro q12 q48 17 q31 49 rfl rfl) _ _ (@Tropic.spot_intro q12 q48 27 _ 49 rfl rfl) (@Tropic.Op.subRow q12 _ q31)))
                                   have q108 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q48 30 q43 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 23 q24 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 27 (col i) 49 rfl rfl)
                                     (Tropic.Op.subRow q12 (col i) q24)
                                   have q109 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q48 _ (@Tropic.Lin.radd q12 q48 q42 _ (@Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) q36 _ (Tropic.spot_intro q12 q48 19 q36 49 rfl rfl) q4 _
                                     (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) (@Tropic.Op.subRow q12 q4 q36))) _ q108
                                   have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q48 _ (@Tropic.Lin.radd q12 q48 q41 _ (@Tropic.spot_intro q12 q48 28 q41 49 rfl rfl) q35 _ (Tropic.spot_intro q12 q48 18 q35 49 rfl rfl) _ _
                                     (Tropic.spot_intro q12 q48 10 (row i) 49 rfl rfl) (@Tropic.Op.subRow q12 _ q35))) _ q109
                                   have q111 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q105 _ q107) _ q110
                                   have q112 := Tropic.Lin.ofZero _ _ true q26 _ (Tropic.Lin.rzPlus _ _ _ q104 _ q111)
                                   have q113 := Tropic.Lin.ofGood _ _ true q26 false _ _ (Tropic.spot_intro q12 q48 14 q33 49 rfl rfl) (Tropic.Op.maxX q12 q30 q31)
                                   have q114 := Tropic.Lin.plus _ _ _ _ _ q112 (Tropic.Pack.spot (Nat.pow 49 14)) q113
                                   have q116 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q48 _ (@Tropic.Lin.radd q12 q48 q40 _ (@Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) q31 _ (Tropic.spot_intro q12 q48 17 q31 49 rfl rfl) _ _
                                     (Tropic.spot_intro q12 q48 27 (col i) 49 rfl rfl) (@Tropic.Op.subRow q12 _ q31))) _ (@Tropic.Lin.rzNeg q12 q48 _ (@Tropic.Lin.radd q12 q48 q41 _ (@Tropic.spot_intro q12 q48 28 q41 49 rfl rfl) q35 _
                                     (Tropic.spot_intro q12 q48 18 q35 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 10 (row i) 49 rfl rfl) (@Tropic.Op.subRow q12 _ q35)))
                                   have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q48 _ (@Tropic.Lin.radd q12 q48 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q34 _
                                     (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) (@Tropic.Op.subRow q12 q34 q26)) _ (@Tropic.Lin.rzPlus q12 q48 _ q105 _ q106)) _ (Tropic.Lin.rzPlus _ _ _ q116 _ q109)
                                   have q118 := Tropic.Lin.ofZero _ _ false q23 _ (Tropic.Lin.rzPlus _ _ _ q104 _ q117)
                                   have q126 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q48 38 q47 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 39 q16 49 rfl rfl)
                                     (Tropic.Op.negRow q12 q4)
                                   have q127 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q48 37 q46 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 32 q44 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 36 (|q4|) 49 rfl rfl)
                                     (Tropic.Op.subRow q12 (|q4|) q44)
                                   have q128 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q48 _ (@Tropic.Lin.radd q12 q48 _ _ (@Tropic.spot_intro q12 q48 40 _ 49 rfl rfl) q47 _ (Tropic.spot_intro q12 q48 38 q47 49 rfl rfl) _ _
                                     (@Tropic.spot_intro q12 q48 36 _ 49 rfl rfl) (@Tropic.Op.subRow q12 _ q47))) _ q127
                                   have q129 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q126 _ q128)
                                   have q130 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q16)
                                   have q131 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q12 q48 39 q16 49 rfl rfl) q130
                                   have q132 := Tropic.Lin.plus _ _ _ _ _ q129 (Tropic.Pack.spot (Nat.pow 49 39)) q131
                                   have q134 := Tropic.spot_intro q12 q48 31 (Tropic.Step.cost q12 q44) 49 rfl rfl
                                   let q135 := Tropic.Mag.join q12 (Tropic.Mag.join q12 q2 q44) q45
                                   have q136 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q135)
                                   have q137 := Tropic.Mag.marked _ _ _ _ _ q134 (Tropic.Mag.rightMark _ _ _ _ q136)
                                   have q138 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q48 _ _ q49) _ q137
                                   have q141 := fun (q139 : Tropic.Good q12 false false q44) => @Iff.mp (0 < q44) (¬Tropic.Good q12 true true q44) (Tropic.Op.ltNot q12 q16 q44) (@And.left _ _ (@Q_large _))
                                     (Tropic.Step.of_zero q12 q44 true q139)
                                   have q142 := Tropic.Mag.weak q12 q48 q135 q52 q44 (Tropic.Pack.spot (Nat.pow 49 32)) (Tropic.spot_intro q12 q48 32 q44 49 rfl rfl) (Tropic.Step.cost q12 q44) (Tropic.Pack.spot (Nat.pow 49 31)) q134
                                     (Tropic.Step.cost_lb q12 q44) q141 (Tropic.Mag.twoMark q12 q135)
                                   have q146 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q48 34 _ 49 rfl rfl) (@Tropic.Mag.rightMark q12 q135 _ q45 (Tropic.Mag.rootMark q12 q135))
                                   have q147 := @Nat.le_of_ble_eq_true (Nat.succ 502950000) 509999999 rfl
                                   have q148 := @Iff.mp _ (¬Tropic.Cmp q12 q44 q45 q13) (@Iff.refl _) (Q_gap q147)
                                   have q149 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q12 q48 33 q45 49 rfl rfl) _ _ (@Tropic.spot_intro q12 q48 34 _ 49 rfl rfl) (Tropic.Step.cost_lb q12 q45) (Tropic.Step.cmp_z _ _ _ _ q148)
                                     (Tropic.Mag.twoMark q12 q135)
                                   have q150 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q135 _ q49) _ (Tropic.Mag.plus _ _ _ _ q146 _ q149)
                                   have q151 := Tropic.checked q12 q48 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 49 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 34))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 34)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 33))))))) 49 rfl rfl
                                   have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 33 q45 49 rfl rfl) q148 q19 _ q150 q151
                                   have q156 := @Iff.mp _ (Tropic.Good q12 true true q46) (Tropic.Op.leSub q12 (|q4|) q44) (note_range a)
                                   have q157 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q12 q48 37 q46 49 rfl rfl) q156
                                   have q159 := Tropic.Lin.ofGood _ _ true q4 false _ _ (@Tropic.spot_intro q12 q48 40 _ 49 rfl rfl) (Tropic.Op.maxY q12 q4 q47)
                                   have q163 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q48 _ (@Tropic.Lin.radd q12 q48 _ _ (@Tropic.spot_intro q12 q48 35 _ 49 rfl rfl) q4 _ (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) _ _
                                     (Tropic.spot_intro q12 q48 36 (|q4|) 49 rfl rfl) (@Tropic.Op.subRow q12 _ q4))) _ q127
                                   have q164 := Tropic.spot_intro q12 q48 35 (Tropic.Op.sub q12 |q4| q4) 49 rfl rfl
                                   have q165 := Tropic.Lin.ofGood _ _ true q4 false _ _ q164 (Tropic.Op.maxX q12 q4 q47)
                                   have q166 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q163) (Tropic.Pack.spot (Nat.pow 49 35)) q165
                                   have q172 := fun (q125 : ¬Tropic.Cmp q12 q2 q4 q13) => have q154 := (fun (q133 : Tropic.Cmp q12 q52 q4 q44) => have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) _ _
                                     (Tropic.spot_intro q12 q48 32 q44 49 rfl rfl) q133 (Tropic.Step.cmp_z _ _ _ _ q125) (Tropic.Mag.twoMark q12 q135) :); have q144 := (Tropic.Mag.plus _ _ _ _ q138 _
                                     (Tropic.Mag.plus _ _ _ _ q142 _ q143) :); have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) q125 q19 _ q144
                                     (@Tropic.checked q12 q48 _ 49 rfl rfl) :); have q153 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q145 q152) (@Tropic.Mag.forceOut q12 q48 q135 q45 q13 _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q15 _ (Tropic.spot_intro q12 q48 2 q15 49 rfl rfl) q54 q19 _ (@Tropic.Mag.weak q12 q48 q135 q2 q15 _ (Tropic.spot_intro q12 q48 2 q15 49 rfl rfl) q13 _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (@tall _ instBigReceipt) q18 (@Tropic.Mag.leftMark q12 q135 q2 q44 q136)) (@Tropic.checked q12 q48 _ 49 rfl rfl)) :); (Tropic.Mag.finish _ _ q153 :) :);
                                     have q155 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q48 32 q44 49 rfl rfl) q154 :); have q158 := (Tropic.Lin.plus q12 q48 true q4 (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 32))) q155 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 37))) q157 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 40)) q159 _ q158 :); have q168 := (fun
                                     (q162 : ¬Tropic.Good q12 true true q4) => Tropic.Lin.finish q12 q48 true q4 true (Tropic.Pack.spot (Nat.pow 49 25)) (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 35)) (Tropic.Pack.spot (Nat.pow 49 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 36)))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 37)) (Tropic.Pack.spot (Nat.pow 49 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 36))))) (Tropic.Pack.spot (Nat.pow 49 35)))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 37))))) (Tropic.Lin.plus _ _ _ _ _ q166 _ q158) 0
                                     (@Tropic.checked q12 q48 _ 49 rfl rfl) q162 :); have q170 := (fun (q161 : Tropic.Good q12 true false q4) => have q169 := (Tropic.Step.sign_zero _ _ q161 (Classical.byContradiction q168) :);
                                     (Tropic.Step.cmp_z _ _ _ _ q125 q169 :) :); (Tropic.Lin.finish q12 q48 true q4 false (Tropic.Pack.spot (Nat.pow 49 25)) (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 38)) (Tropic.Pack.spot (Nat.pow 49 25))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 49 39)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 40))
                                                                                    (Tropic.Pack.spot (Nat.pow 49 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                    (Nat.pow 49 37)) (Tropic.Pack.spot (Nat.pow 49 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 36)))))) (Tropic.Pack.spot (Nat.pow 49 39)))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 40)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 32))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 49 37)))))) (Tropic.Lin.plus _ _ _ _ _ q132 _ q160) 0 (@Tropic.checked q12 q48 _ 49 rfl rfl) q170 :)
                                   have q173 := Tropic.Op.impApp _ _ (@Scale.res_approx receipt q4) (Classical.byContradiction q172)
                                   have q174 := @Iff.mp _ (¬Tropic.Cmp q12 q2 q13 q42) (@Iff.refl _) q173
                                   have q176 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q48 11 q21 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 12 q29 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 13 q30 49 rfl rfl) rfl
                                   have q177 := Tropic.Lin.rzPlus _ _ _ q176 _ (@Tropic.Lin.rzPlus q12 q48 _ (@Tropic.Lin.radd q12 q48 q33 _ (Tropic.spot_intro q12 q48 14 q33 49 rfl rfl) q30 _
                                     (Tropic.spot_intro q12 q48 13 q30 49 rfl rfl) q32 _ (Tropic.spot_intro q12 q48 15 q32 49 rfl rfl) (@Tropic.Op.subRow q12 q32 q30)) _ (@Tropic.Lin.rzNeg q12 q48 _ q98))
                                   have q178 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q48 _ q101) _ (@Tropic.Lin.rzPlus q12 q48 _ (@Tropic.Lin.rzNeg q12 q48 _ q102) _ (@Tropic.Lin.radd q12 q48 q26 _
                                     (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q24 _ (Tropic.spot_intro q12 q48 23 q24 49 rfl rfl) q25 _ (Tropic.spot_intro q12 q48 22 q25 49 rfl rfl) (@Tropic.Op.subRow q12 q25 q24)))
                                   have q179 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q48 _ q105) _ (@Tropic.Lin.rzPlus q12 q48 _ (@Tropic.Lin.rzNeg q12 q48 _ q106) _ (@Tropic.Lin.radd q12 q48 q40 _
                                     (@Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) q31 _ (Tropic.spot_intro q12 q48 17 q31 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 27 (col i) 49 rfl rfl) (@Tropic.Op.subRow q12 _ q31)))
                                   have q180 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q48 28 q41 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 18 q35 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 10 (row i) 49 rfl rfl)
                                     (Tropic.Op.subRow q12 (row i) q35)
                                   have q181 := Tropic.Lin.rzPlus _ _ _ q180 _ (@Tropic.Lin.rzPlus q12 q48 _ (@Tropic.Lin.radd q12 q48 q42 _ (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) q36 _
                                     (Tropic.spot_intro q12 q48 19 q36 49 rfl rfl) q4 _ (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) (@Tropic.Op.subRow q12 q4 q36)) _ (@Tropic.Lin.rzNeg q12 q48 _ q108))
                                   have q182 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q177 _ q178) _ (Tropic.Lin.rzPlus _ _ _ q179 _ q181)
                                   have q192 := Tropic.Lin.ofGood _ _ true q34 false _ _ (Tropic.spot_intro q12 q48 21 q38 49 rfl rfl) (Tropic.Op.maxX q12 q37 q24)
                                   have q238 := fun (q203 : ¬Tropic.Cmp q12 (Scale.v G) q4 q13) => have q213 := (fun (q208 : Tropic.Cmp q12 q52 q4 q36) => have q209 := (Tropic.Step.cmp_link _ _ _ _ q208 (Tropic.Step.cmp_z _ _ _ _ q203) :);
                                     have q210 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q48 19 q36 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (@Scale.R.mod receipt q7) q209 q91 :);
                                     have q211 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 19 q36 49 rfl rfl) q208 (Tropic.Step.cmp_z _ _ _ _ q203) (Tropic.Mag.twoMark q12
                                     (Scale.v G)) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) q203 q19 _
                                     (Tropic.Mag.plus _ _ _ _ q210 _ q211) (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q212 :) :); have q214 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                     (Tropic.spot_intro q12 q48 19 q36 49 rfl rfl) q213 :); have q219 := (fun (q207 : ¬Tropic.Cmp q12 q52 q4 q42) => have q215 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                     (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) q207 :); have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))) q214 (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 29))) q215 :); have q217 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q48 _ q4 _ (@Tropic.Lin.radd q12 q48 q42 _ (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) q36 _
                                     (Tropic.spot_intro q12 q48 19 q36 49 rfl rfl) q4 _ (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) (@Tropic.Op.subRow q12 q4 q36))) _ q216 :); (Tropic.Lin.finish q12 q48 false q4 true (Tropic.Pack.spot
                                     (Nat.pow 49 25)) (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 29)) (Tropic.Pack.spot (Nat.pow 49 19)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 29))))) q217 0
                                     (@Tropic.checked q12 q48 _ 49 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q203) :) :); have q220 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q219) (Tropic.Step.cmp_z _ _ _ _ q203) :);
                                     have q222 := (fun (q206 : ¬Tropic.Cmp q12 q2 q13 q42) => have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) _ _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q206 q220 _ (@Tropic.Mag.plus q12 q48 q2 _ (@Tropic.Mag.strong q12 q48 q2 _ q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q4 _
                                     (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) q203 q19) _ (@Tropic.Mag.weak q12 q48 q2 q52 q4 _ (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) q42 _ (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl)
                                     (Classical.byContradiction q219) (Tropic.Step.cmp_z _ _ _ _ q203) (@Tropic.Mag.twoMark q12 q2))) (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q221 :) :); have q224 := (fun
                                     (q205 : Tropic.Cmp q12 q2 q4 q13) => @Iff.mp _ (¬Tropic.Cmp q12 q2 q13 q42) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx receipt q4) q205) (Classical.byContradiction q222) :);
                                     have q227 := (fun (q204 : Tropic.Cmp q12 q52 q4 q44) => have q225 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) _ _
                                     (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) q224 q19 _ (@Tropic.Mag.plus q12 q48 q135 _ q138 _ (@Tropic.Mag.plus q12 q48 q135 _ q142 _ (@Tropic.Mag.weak q12 q48 q135 q52 q4 _
                                     (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) q44 _ (Tropic.spot_intro q12 q48 32 q44 49 rfl rfl) q204 (Tropic.Step.cmp_z _ _ _ _ q203) (Tropic.Mag.twoMark q12 q135))))
                                     (@Tropic.checked q12 q48 _ 49 rfl rfl) :); have q226 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q225 q152) (@Tropic.Mag.forceOut q12 q48 q135 q45 q13 _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q15 _ (Tropic.spot_intro q12 q48 2 q15 49 rfl rfl) q54 q19 _ (@Tropic.Mag.weak q12 q48 q135 q2 q15 _ (Tropic.spot_intro q12 q48 2 q15 49 rfl rfl) q13 _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (@tall _ instBigReceipt) q18 (@Tropic.Mag.leftMark q12 q135 q2 q44 q136)) (@Tropic.checked q12 q48 _ 49 rfl rfl)) :); (Tropic.Mag.finish _ _ q226 :) :);
                                     have q228 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q48 32 q44 49 rfl rfl) q227 :); have q229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 32))) q228 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 37))) q157 :); have q230 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 40)) q159 _ q229 :); have q234 := (fun
                                     (q232 : ¬Tropic.Good q12 true true q4) => Tropic.Lin.finish q12 q48 true q4 true (Tropic.Pack.spot (Nat.pow 49 25)) (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 35)) (Tropic.Pack.spot (Nat.pow 49 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 36)))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 37)) (Tropic.Pack.spot (Nat.pow 49 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 36))))) (Tropic.Pack.spot (Nat.pow 49 35)))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 37))))) (@Tropic.Lin.plus q12 q48 _ q4 _ q166 _ q229) 0
                                     (@Tropic.checked q12 q48 _ 49 rfl rfl) q232 :); have q236 := (fun (q231 : Tropic.Good q12 true false q4) => have q235 := (Tropic.Step.sign_zero _ _ q231 (Classical.byContradiction q234) :);
                                     (Tropic.Step.cmp_z _ _ _ _ q203 q235 :) :); (Tropic.Lin.finish q12 q48 true q4 false (Tropic.Pack.spot (Nat.pow 49 25)) (Tropic.spot_intro q12 q48 25 q4 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 38)) (Tropic.Pack.spot (Nat.pow 49 25))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 49 39)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 40))
                                                                                    (Tropic.Pack.spot (Nat.pow 49 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                    (Nat.pow 49 37)) (Tropic.Pack.spot (Nat.pow 49 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 36)))))) (Tropic.Pack.spot (Nat.pow 49 39)))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 40)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 32))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 49 37)))))) (Tropic.Lin.plus _ _ _ _ _ q132 _ q230) 0 (@Tropic.checked q12 q48 _ 49 rfl rfl) q236 :)
                                   have q239 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q238)
                                   have q240 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q39) (@Iff.refl _) q239
                                   have q247 := fun (q245 : ¬Tropic.Cmp q12 (Scale.v G) (col i) q13) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q12 q48 _ _ q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) _ _
                                     (Tropic.spot_intro q12 q48 27 (col i) 49 rfl rfl) q245 q19 _ (@Tropic.Mag.weak q12 q48 _ q2 _ _ (Tropic.spot_intro q12 q48 27 (col i) 49 rfl rfl) q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl)
                                     (@col_mod i) (@Tropic.Step.cmp_z q12 _ _ q13 q245) q91) (@Tropic.checked q12 q48 _ 49 rfl rfl))
                                   have q248 := Tropic.Op.impApp _ _ (@Scale.res_approx G (col i)) (Classical.byContradiction q247)
                                   have q249 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v G) q13 q40) (@Iff.refl _) q248
                                   have q379 := fun (q1 : ¬AlmostEq q2 q6 q9) => have q185 := (fun (q184 : ¬Tropic.Cmp q12 q2 q13 q23) => q1 (@Iff.mpr _ _ (@Iff.refl _) q184) :); have q186 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q185) q19 :); have q197 := (fun (q195 : Tropic.Cmp q12 q52 q23 q22) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q12 q48 _ _ q22 _
                                     (Tropic.spot_intro q12 q48 5 q22 49 rfl rfl) q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q96 (@Tropic.Step.cmp_link q12 q52 q23 q22 q195 q186) _ (@Tropic.Mag.plus q12 q48 _ _
                                     (@Tropic.Mag.weak q12 q48 _ q2 q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Classical.byContradiction q185) q19 q91) _
                                     (@Tropic.Mag.weak q12 q48 _ q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q22 _ (Tropic.spot_intro q12 q48 5 q22 49 rfl rfl) q195 q186 (Tropic.Mag.twoMark q12 (Scale.v G))))
                                     (@Tropic.checked q12 q48 _ 49 rfl rfl)) :); have q198 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q48 5 q22 49 rfl rfl) q197 :); have q242 := (fun
                                     (q202 : Tropic.Cmp q12 q52 q23 q39) => have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 24 q39 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q240
                                     (Tropic.Step.cmp_link _ _ _ _ q202 q186) _ (@Tropic.Mag.plus q12 q48 _ _ (@Tropic.Mag.weak q12 q48 _ q2 q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _
                                     (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Classical.byContradiction q185) q19 q91) _ (@Tropic.Mag.weak q12 q48 _ q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q39 _
                                     (Tropic.spot_intro q12 q48 24 q39 49 rfl rfl) q202 q186 (Tropic.Mag.twoMark q12 (Scale.v G)))) (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q241 :) :);
                                     have q243 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q48 24 q39 49 rfl rfl) q242 :); have q251 := (fun (q244 : Tropic.Cmp q12 q52 q23 q40) =>
                                     have q250 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q249 (Tropic.Step.cmp_link _ _ _ _ q244 q186) _
                                     (@Tropic.Mag.plus q12 q48 _ _ (@Tropic.Mag.weak q12 q48 _ q2 q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl)
                                     (Classical.byContradiction q185) q19 q91) _ (@Tropic.Mag.weak q12 q48 _ q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q40 _ (Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) q244 q186
                                     (Tropic.Mag.twoMark q12 (Scale.v G)))) (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q250 :) :); have q252 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                     (Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) q251 :); have q253 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24))) q243 (Tropic.Pack.spot (Nat.pow 49 26)) q252 :);
                                     have q256 := (fun (q254 : Tropic.Cmp q12 q52 q23 q41) => have q255 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 28 q41 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl)
                                     (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ _) (row_mod i))) (Tropic.Step.cmp_link _ _ _ _ q254 q186) _ (@Tropic.Mag.plus q12 q48 q2 _ (@Tropic.Mag.weak q12 q48 q2 q2 q13 _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Classical.byContradiction q185) q19 (@Tropic.Mag.rootMark q12 q2)) _
                                     (@Tropic.Mag.weak q12 q48 q2 q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q41 _ (Tropic.spot_intro q12 q48 28 q41 49 rfl rfl) q254 q186 (@Tropic.Mag.twoMark q12 q2)))
                                     (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q255 :) :); have q257 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q48 28 q41 49 rfl rfl) q256 :);
                                     have q260 := (fun (q258 : Tropic.Cmp q12 q52 q23 q42) => have q259 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q174
                                     (Tropic.Step.cmp_link _ _ _ _ q258 q186) _ (@Tropic.Mag.plus q12 q48 q2 _ (@Tropic.Mag.weak q12 q48 q2 q2 q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _
                                     (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Classical.byContradiction q185) q19 (@Tropic.Mag.rootMark q12 q2)) _ (@Tropic.Mag.weak q12 q48 q2 q52 q23 _
                                     (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q42 _ (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) q258 q186 (@Tropic.Mag.twoMark q12 q2))) (@Tropic.checked q12 q48 _ 49 rfl rfl) :);
                                     (Tropic.Mag.finish _ _ q259 :) :); have q261 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) q260 :); have q264 := (fun (q262 : Tropic.Cmp q12 q52 q23 q43) =>
                                     have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 30 q43 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _
                                     (@Scale.res_approx _ _) (@col_mod i))) (Tropic.Step.cmp_link _ _ _ _ q262 q186) _ (@Tropic.Mag.plus q12 q48 q2 _ (@Tropic.Mag.weak q12 q48 q2 q2 q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _
                                     (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Classical.byContradiction q185) q19 (@Tropic.Mag.rootMark q12 q2)) _ (@Tropic.Mag.weak q12 q48 q2 q52 q23 _
                                     (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q43 _ (Tropic.spot_intro q12 q48 30 q43 49 rfl rfl) q262 q186 (@Tropic.Mag.twoMark q12 q2))) (@Tropic.checked q12 q48 _ 49 rfl rfl) :);
                                     (Tropic.Mag.finish _ _ q263 :) :); have q265 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q48 30 q43 49 rfl rfl) q264 :); have q266 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                     (Nat.pow 49 29)) q261 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 30))) q265 :); have q267 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 28)) q257 _ q266 :);
                                     have q293 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Classical.byContradiction q185) q19
                                     (Tropic.Mag.rootMark q12 q2) :); have q317 := (fun (q123 : Tropic.Cmp q12 q52 q23 q34) => have q188 := (fun (q183 : ¬Tropic.Good q12 false false q33) => Tropic.Step.cmp_link _ _ _ _ q123 q186
                                     (Tropic.Op.maxComp q12 q30 q31 q183) :); have q189 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q188) :); have q190 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _
                                     (Tropic.spot_intro q12 q48 14 q33 49 rfl rfl) q189 :); have q191 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q34 _ q182) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))) q190 :);
                                     have q200 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q12 q48 14 q33 49 rfl rfl) (Classical.byContradiction q188) :); have q201 := (Tropic.Lin.plus _ _ _ _ _ q118 (Tropic.Pack.spot
                                     (Nat.pow 49 14)) q200 :); have q270 := (fun (q193 : Tropic.Good q12 false false q38) => have q194 := (Tropic.Lin.ofGood _ _ false q23 true _ _ (Tropic.spot_intro q12 q48 21 q38 49 rfl rfl) q193 :);
                                     have q199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))) q194 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))) q198 :); have q268 := (Tropic.Lin.plus _ _ _ _ _
                                     (Tropic.Lin.plus _ _ _ _ _ q201 _ q199) _ (Tropic.Lin.plus _ _ _ _ _ q253 _ q267) :); (Tropic.Lin.finish q12 q48 false q23 false (Tropic.Pack.spot (Nat.pow 49 6))
                                     (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 49 16)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18))
                                     (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.Pack.spot
                                     (Nat.pow 49 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 23)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 7)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 49 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 25))))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 26)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 27))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 28)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))))))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 29)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 25)))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 30)) (Tropic.Pack.spot (Nat.pow 49 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 27)))))))) (Tropic.Pack.spot (Nat.pow 49 14)))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 24))) (Tropic.Pack.spot (Nat.pow 49 26))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 28)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 29)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 30))))))) q268 0 (@Tropic.checked q12 q48 _ 49 rfl rfl) q186 :) :); have q271 := (Tropic.Step.of_zero _ q26 true (Tropic.Op.maxComp q12 q37 q24 q270) :);
                                     have q272 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q271 :); have q276 := (fun (q273 : Tropic.Promo q12 false q34 q22) =>
                                     have q274 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q273) (Tropic.Step.cmp_link _ _ _ _ q123 q186) :); have q275 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q12 q48 5 q22 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q96 q274 _ (@Tropic.Mag.plus q12 q48 _ _ (@Tropic.Mag.weak q12 q48 _ q2 q13 _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Classical.byContradiction q185) q19 q91) _ (@Tropic.Mag.plus q12 q48 _ _
                                     (@Tropic.Mag.weak q12 q48 _ q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q123 q186 (Tropic.Mag.twoMark q12 (Scale.v G))) _
                                     (@Tropic.Mag.weak q12 q48 _ q52 q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q22 _ (Tropic.spot_intro q12 q48 5 q22 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q273)
                                     (Tropic.Step.cmp_link _ _ _ _ q123 q186) (Tropic.Mag.twoMark q12 (Scale.v G))))) (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q275 :) :);
                                     have q277 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q48 5 q22 49 rfl rfl) q276 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7))) q272
                                     (Tropic.Pack.spot (Nat.pow 49 5)) q277 :); have q279 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 21)) q192 _ q278 :); have q283 := (fun (q280 : Tropic.Promo q12 false q34 q39) =>
                                     have q281 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q280) (Tropic.Step.cmp_link _ _ _ _ q123 q186) :); have q282 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q12 q48 24 q39 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q240 q281 _ (@Tropic.Mag.plus q12 q48 _ _ (@Tropic.Mag.weak q12 q48 _ q2 q13 _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Classical.byContradiction q185) q19 q91) _ (@Tropic.Mag.plus q12 q48 _ _
                                     (@Tropic.Mag.weak q12 q48 _ q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q123 q186 (Tropic.Mag.twoMark q12 (Scale.v G))) _
                                     (@Tropic.Mag.weak q12 q48 _ q52 q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q39 _ (Tropic.spot_intro q12 q48 24 q39 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q280)
                                     (Tropic.Step.cmp_link _ _ _ _ q123 q186) (Tropic.Mag.twoMark q12 (Scale.v G))))) (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q282 :) :);
                                     have q284 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q48 24 q39 49 rfl rfl) q283 :); have q288 := (fun (q285 : Tropic.Promo q12 true q34 q40) =>
                                     have q286 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q285) (Tropic.Step.cmp_link _ _ _ _ q123 q186) :); have q287 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q249 q286 _ (@Tropic.Mag.plus q12 q48 _ _ (@Tropic.Mag.weak q12 q48 _ q2 q13 _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Classical.byContradiction q185) q19 q91) _ (@Tropic.Mag.plus q12 q48 _ _
                                     (@Tropic.Mag.weak q12 q48 _ q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q123 q186 (Tropic.Mag.twoMark q12 (Scale.v G))) _
                                     (@Tropic.Mag.weak q12 q48 _ q52 q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q40 _ (Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q285)
                                     (Tropic.Step.cmp_link _ _ _ _ q123 q186) (Tropic.Mag.twoMark q12 (Scale.v G))))) (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q287 :) :);
                                     have q289 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) q288 :); have q290 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 24)) q284 (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 49 26))) q289 :); have q296 := (fun (q291 : Tropic.Promo q12 true q34 q41) => have q292 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q291)
                                     (Tropic.Step.cmp_link _ _ _ _ q123 q186) :); have q294 := (Tropic.Mag.plus _ _ _ _ q293 _ (@Tropic.Mag.plus q12 q48 q2 _ (@Tropic.Mag.weak q12 q48 q2 q52 q23 _
                                     (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q123 q186 (@Tropic.Mag.twoMark q12 q2)) _ (@Tropic.Mag.weak q12 q48 q2 q52 q34 _
                                     (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q41 _ (Tropic.spot_intro q12 q48 28 q41 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q291) (Tropic.Step.cmp_link _ _ _ _ q123 q186)
                                     (@Tropic.Mag.twoMark q12 q2))) :); have q295 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 28 q41 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                     (@Tropic.Op.impApp _ _ (@Scale.res_approx _ _) (row_mod i))) q292 _ q294 (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q295 :) :); have q297 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                     (Tropic.spot_intro q12 q48 28 q41 49 rfl rfl) q296 :); have q305 := (fun (q303 : Tropic.Good q12 true true q34) => have q304 := (Tropic.Step.sign_zero _ q34 (Tropic.Op.maxY q12 q30 q31) q303 :);
                                     (Tropic.Step.cmp_link _ _ _ _ q123 q186 q304 :) :); have q312 := (fun (q124 : ¬Tropic.Promo q12 false q34 q43) => have q299 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                     (Tropic.spot_intro q12 q48 30 q43 49 rfl rfl) q124 :); have q307 := (fun (q175 : ¬Tropic.Promo q12 true q34 q42) => have q298 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                     (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) q175 :); have q300 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 29))) q298 (Tropic.Pack.spot (Nat.pow 49 30)) q299 :);
                                     have q301 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 28))) q297 _ q300 :); have q302 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q191 _ q279) _
                                     (Tropic.Lin.plus _ _ _ _ _ q290 _ q301) :); (Tropic.Lin.finish q12 q48 true q34 true (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 49 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))))))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20)))))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.Pack.spot (Nat.pow 49 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))))) (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 25))))) (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 26)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 27)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 49 28)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 49 29)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 30))
                                     (Tropic.Pack.spot (Nat.pow 49 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 27))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.spot (Nat.pow 49 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 49 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 28))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 29))) (Tropic.Pack.spot
                                     (Nat.pow 49 30)))))) q302 0 (@Tropic.checked q12 q48 _ 49 rfl rfl) q305 :) :); have q308 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q307) :);
                                     have q309 := (Tropic.Step.cmp_link _ q52 _ _ q308 (Tropic.Step.cmp_link _ _ _ _ q123 q186) :); have q310 := (Tropic.Mag.plus _ _ _ _ q293 _ (@Tropic.Mag.plus q12 q48 q2 _
                                     (@Tropic.Mag.weak q12 q48 q2 q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q123 q186 (@Tropic.Mag.twoMark q12 q2)) _
                                     (@Tropic.Mag.weak q12 q48 q2 q52 q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q42 _ (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) q308 (Tropic.Step.cmp_link _ _ _ _ q123 q186)
                                     (@Tropic.Mag.twoMark q12 q2))) :); have q311 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q174 q309 _ q310
                                     (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q311 :) :); have q313 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q312) :);
                                     have q314 := (Tropic.Step.cmp_link _ q52 _ _ q313 (Tropic.Step.cmp_link _ _ _ _ q123 q186) :); have q315 := (Tropic.Mag.plus _ _ _ _ q293 _ (@Tropic.Mag.plus q12 q48 q2 _
                                     (@Tropic.Mag.weak q12 q48 q2 q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q123 q186 (@Tropic.Mag.twoMark q12 q2)) _
                                     (@Tropic.Mag.weak q12 q48 q2 q52 q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q43 _ (Tropic.spot_intro q12 q48 30 q43 49 rfl rfl) q313 (Tropic.Step.cmp_link _ _ _ _ q123 q186)
                                     (@Tropic.Mag.twoMark q12 q2))) :); have q316 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 30 q43 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                     (@Tropic.Op.impApp _ _ (@Scale.res_approx _ _) (@col_mod i))) q314 _ q315 (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q316 :) :);
                                     have q318 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q317 :); have q323 := (fun (q122 : ¬Tropic.Cmp q12 q52 q23 q26) =>
                                     have q319 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q122 :); have q320 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 16)) q318 (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 49 7))) q319 :); have q321 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q48 _ q23 _ (@Tropic.Lin.radd q12 q48 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q26 _
                                     (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q34 _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) (@Tropic.Op.subRow q12 q34 q26))) _ q320 :); (Tropic.Lin.finish q12 q48 false q23 false (Tropic.Pack.spot
                                     (Nat.pow 49 6)) (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 49 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7))))) q321 0 (@Tropic.checked q12 q48 _ 49 rfl rfl) q186 :) :);
                                     have q325 := (fun (q121 : ¬Tropic.Good q12 false false q38) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q323) q186 (Tropic.Op.maxComp q12 q37 q24 q121) :);
                                     have q326 := (Tropic.Lin.ofGood _ _ false q23 true _ _ (Tropic.spot_intro q12 q48 21 q38 49 rfl rfl) (Classical.byContradiction q325) :); have q327 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 49 21))) q326 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))) q198 :); have q330 := (fun (q115 : Tropic.Good q12 false false q33) =>
                                     have q119 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q12 q48 14 q33 49 rfl rfl) q115 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ q118 (Tropic.Pack.spot (Nat.pow 49 14)) q119 :);
                                     have q328 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q120 _ q327) _ (Tropic.Lin.plus _ _ _ _ _ q253 _ q267) :); (Tropic.Lin.finish q12 q48 false q23 false (Tropic.Pack.spot (Nat.pow 49 6))
                                     (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 49 16)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18))
                                     (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.Pack.spot
                                     (Nat.pow 49 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 23)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 7)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 49 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 25))))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 26)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 27))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 28)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))))))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 29)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 25)))))
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 30)) (Tropic.Pack.spot (Nat.pow 49 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 27)))))))) (Tropic.Pack.spot (Nat.pow 49 14)))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 24))) (Tropic.Pack.spot (Nat.pow 49 26))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 28)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 29)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 30))))))) q328 0 (@Tropic.checked q12 q48 _ 49 rfl rfl) q186 :) :); have q331 := (Tropic.Step.of_zero _ q34 true (Tropic.Op.maxComp q12 q30 q31 q330) :);
                                     have q332 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q12 q48 16 q34 49 rfl rfl) q331 :); have q333 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q325) :);
                                     have q334 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q12 q48 21 q38 49 rfl rfl) q333 :); have q339 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q323) q186 :);
                                     have q342 := (fun (q338 : Tropic.Promo q12 true q26 q39) => have q340 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q338) q339 :); have q341 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q12 q48 24 q39 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q240 q340 _ (@Tropic.Mag.plus q12 q48 _ _ (@Tropic.Mag.weak q12 q48 _ q2 q13 _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Classical.byContradiction q185) q19 q91) _ (@Tropic.Mag.plus q12 q48 _ _
                                     (@Tropic.Mag.weak q12 q48 _ q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) (Classical.byContradiction q323) q186 (Tropic.Mag.twoMark q12
                                     (Scale.v G))) _ (@Tropic.Mag.weak q12 q48 _ q52 q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q39 _ (Tropic.spot_intro q12 q48 24 q39 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q338) q339
                                     (Tropic.Mag.twoMark q12 (Scale.v G))))) (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q341 :) :); have q343 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                     (Tropic.spot_intro q12 q48 24 q39 49 rfl rfl) q342 :); have q347 := (fun (q344 : Tropic.Promo q12 false q26 q40) => have q345 := (Tropic.Step.cmp_link _ q52 _ _
                                     (Tropic.Step.promo_cmp _ _ _ _ q344) q339 :); have q346 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q249 q345 _
                                     (@Tropic.Mag.plus q12 q48 _ _ (@Tropic.Mag.weak q12 q48 _ q2 q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl)
                                     (Classical.byContradiction q185) q19 q91) _ (@Tropic.Mag.plus q12 q48 _ _ (@Tropic.Mag.weak q12 q48 _ q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q26 _
                                     (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) (Classical.byContradiction q323) q186 (Tropic.Mag.twoMark q12 (Scale.v G))) _ (@Tropic.Mag.weak q12 q48 _ q52 q26 _
                                     (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q40 _ (Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q344) q339 (Tropic.Mag.twoMark q12 (Scale.v G)))))
                                     (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q346 :) :); have q348 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q48 26 q40 49 rfl rfl) q347 :);
                                     have q349 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24))) q343 (Tropic.Pack.spot (Nat.pow 49 26)) q348 :); have q354 := (fun (q350 : Tropic.Promo q12 false q26 q41) =>
                                     have q351 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q350) q339 :); have q352 := (Tropic.Mag.plus _ _ _ _ q293 _ (@Tropic.Mag.plus q12 q48 q2 _
                                     (@Tropic.Mag.weak q12 q48 q2 q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) (Classical.byContradiction q323) q186
                                     (@Tropic.Mag.twoMark q12 q2)) _ (@Tropic.Mag.weak q12 q48 q2 q52 q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q41 _ (Tropic.spot_intro q12 q48 28 q41 49 rfl rfl)
                                     (Tropic.Step.promo_cmp _ _ _ _ q350) q339 (@Tropic.Mag.twoMark q12 q2))) :); have q353 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 28 q41 49 rfl rfl) _ _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ _) (row_mod i))) q351 _ q352 (@Tropic.checked q12 q48 _ 49 rfl rfl) :);
                                     (Tropic.Mag.finish _ _ q353 :) :); have q355 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q48 28 q41 49 rfl rfl) q354 :); have q360 := (fun (q356 : Tropic.Promo q12 false q26 q42) =>
                                     have q357 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q356) q339 :); have q358 := (Tropic.Mag.plus _ _ _ _ q293 _ (@Tropic.Mag.plus q12 q48 q2 _
                                     (@Tropic.Mag.weak q12 q48 q2 q52 q23 _ (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) (Classical.byContradiction q323) q186
                                     (@Tropic.Mag.twoMark q12 q2)) _ (@Tropic.Mag.weak q12 q48 q2 q52 q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q42 _ (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl)
                                     (Tropic.Step.promo_cmp _ _ _ _ q356) q339 (@Tropic.Mag.twoMark q12 q2))) :); have q359 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) _ _
                                     (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q174 q357 _ q358 (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q359 :) :); have q361 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                     (Tropic.spot_intro q12 q48 29 q42 49 rfl rfl) q360 :); have q366 := (fun (q362 : Tropic.Promo q12 true q26 q43) => have q363 := (Tropic.Step.cmp_link _ q52 _ _
                                     (Tropic.Step.promo_cmp _ _ _ _ q362) q339 :); have q364 := (Tropic.Mag.plus _ _ _ _ q293 _ (@Tropic.Mag.plus q12 q48 q2 _ (@Tropic.Mag.weak q12 q48 q2 q52 q23 _
                                     (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) (Classical.byContradiction q323) q186 (@Tropic.Mag.twoMark q12 q2)) _
                                     (@Tropic.Mag.weak q12 q48 q2 q52 q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q43 _ (Tropic.spot_intro q12 q48 30 q43 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q362) q339
                                     (@Tropic.Mag.twoMark q12 q2))) :); have q365 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q48 30 q43 49 rfl rfl) _ _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                     (@Tropic.Op.impApp _ _ (@Scale.res_approx _ _) (@col_mod i))) q363 _ q364 (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q365 :) :); have q367 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                     (Tropic.spot_intro q12 q48 30 q43 49 rfl rfl) q366 :); have q368 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 29)) q361 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 30))) q367 :);
                                     have q369 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 28)) q355 _ q368 :); have q374 := (fun (q371 : Tropic.Good q12 true true q26) => have q372 := (Tropic.Step.sign_zero _ q26
                                     (Tropic.Op.maxY q12 q37 q24) q371 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q323) q186 q372 :) :); have q376 := (fun (q97 : ¬Tropic.Cmp q12 q52 q26 q22) =>
                                     have q335 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q48 5 q22 49 rfl rfl) q97 :); have q336 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))) q334
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))) q335 :); have q337 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))) q332 _ q336 :);
                                     have q370 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q114 _ q337) _ (Tropic.Lin.plus _ _ _ _ _ q349 _ q369) :); (Tropic.Lin.finish q12 q48 true q26 true (Tropic.Pack.spot (Nat.pow 49 7))
                                     (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 49 16)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18))
                                     (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.Pack.spot
                                     (Nat.pow 49 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 23)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 11)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 49 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 26)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 27))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 28)) (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 29)) (Tropic.Pack.spot (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 30)) (Tropic.Pack.spot (Nat.pow 49 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 27)))))))) (Tropic.Pack.spot
                                     (Nat.pow 49 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 49 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24))) (Tropic.Pack.spot (Nat.pow 49 26))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 28))
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 30))))))) q370 0 (@Tropic.checked q12 q48 _ 49 rfl rfl) q374 :) :);
                                     have q377 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q376) q339 :); have q378 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 49 rfl rfl) _ _
                                     (@Tropic.spot_intro _ _ 1 _ 49 rfl rfl) q96 q377 _ (@Tropic.Mag.plus q12 q48 _ _ (@Tropic.Mag.weak q12 q48 _ q2 q13 _ (Tropic.spot_intro q12 q48 1 q13 49 rfl rfl) q23 _
                                     (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) (Classical.byContradiction q185) q19 q91) _ (@Tropic.Mag.plus q12 q48 _ _ (@Tropic.Mag.weak q12 q48 _ q52 q23 _
                                     (Tropic.spot_intro q12 q48 6 q23 49 rfl rfl) q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) (Classical.byContradiction q323) q186 (Tropic.Mag.twoMark q12 (Scale.v G))) _
                                     (@Tropic.Mag.weak q12 q48 _ q52 q26 _ (Tropic.spot_intro q12 q48 7 q26 49 rfl rfl) q22 _ (Tropic.spot_intro q12 q48 5 q22 49 rfl rfl) (Classical.byContradiction q376) q339 (Tropic.Mag.twoMark q12
                                     (Scale.v G))))) (@Tropic.checked q12 q48 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q378 :)
                                   exact Classical.byContradiction q379)
                                | (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 _
                                   let q2 := Scale.v receipt
                                   let q3 := Scale.res G (col i)
                                   let q4 := Scale.R.val (Scale.res G (row i) - q3)
                                   let q5 := Scale.R.val (Scale.res receipt (row i) - Scale.res receipt (col i))
                                   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                   let q9 := Tropic.Step.two q8
                                   let q10 := q4 - q5
                                   let q11 := Scale.R.val (Scale.res receipt (col i))
                                   let q12 := Scale.R.val (Scale.res receipt (row i))
                                   let q13 := Tropic.Step.one q8
                                   let q14 := row i - Scale.R.val (Scale.res G (row i))
                                   let q15 := col i - Scale.R.val q3
                                   let q16 := Slack 600000000
                                   let q17 := Tropic.Step.cost q8 q2
                                   have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q19 := Tropic.Op.sub q8 2 q2
                                   let q20 : (Tropic.Basis q8) := { base := 27, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => col i - q11) fun h => q13) (Tropic.fork q8 2 (fun h => q10)
                                                                      (Tropic.fork q8 3 (fun h => Scale.R.val (Scale.res G (row i)) - Scale.R.val q3) fun h => Scale.R.val q3))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => Scale.R.val
                                                                      (Scale.res G (row i))) fun h => q12 - q11) (Tropic.fork q8 7 (fun h => q11) (Tropic.fork q8 8 (fun h => q12) fun h => q14)))) (Tropic.fork q8 14 (Tropic.fork q8 11
                                     (Tropic.fork q8 10 (fun h => row i) fun h => q15) (Tropic.fork q8 12 (fun h => col i) (Tropic.fork q8 13 (fun h => row i - q12) fun h => Tropic.Step.cost q8 q16))) (Tropic.fork q8 16 (Tropic.fork q8 15
                                     (fun h => q16) fun h => q17) (Tropic.fork q8 17 (fun h => q2) (Tropic.fork q8 18 (fun h => 2) fun h => q19)))) }
                                   have q21 := Tropic.spot_intro q8 q20 6 (q12 - q11) 27 rfl rfl
                                   have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q8 q20 7 q11 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 8 q12 27 rfl rfl) (Tropic.Op.subRow q8 q12 q11)
                                   have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q20 q10 _ (@Tropic.spot_intro q8 q20 2 q10 27 rfl rfl) _ _ q21 _ _ (@Tropic.spot_intro q8 q20 3 _ 27 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ _ _ (@Tropic.spot_intro q8 _ 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 4 _ 27 rfl rfl) _ _
                                     (@Tropic.spot_intro q8 _ 5 _ 27 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
                                   have q25 := Tropic.spot_intro q8 q20 4 (Scale.R.val q3) 27 rfl rfl
                                   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 11 q15 27 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro q8 q20 12 (col i) 27 rfl rfl) (Tropic.Op.subRow q8 (col i) (Scale.R.val q3))
                                   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q14 _ (@Tropic.spot_intro q8 q20 9 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 5 _ 27 rfl rfl) _ _
                                     (@Tropic.spot_intro q8 q20 10 _ 27 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ q26
                                   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 13 _ 27 rfl rfl) q12 _ (Tropic.spot_intro q8 q20 8 q12 27 rfl rfl) _ _
                                     (@Tropic.spot_intro q8 q20 10 _ 27 rfl rfl) (@Tropic.Op.subRow q8 _ q12)) _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 0 _ 27 rfl rfl) q11 _
                                     (Tropic.spot_intro q8 q20 7 q11 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 12 (col i) 27 rfl rfl) (@Tropic.Op.subRow q8 _ q11)))
                                   have q29 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
                                   have q34 := fun (q32 : Tropic.Good q8 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q16) (@And.left _ _ (@Slack_growth _))
                                     (Tropic.Step.of_zero q8 q16 true q32)
                                   have q35 := Tropic.Step.cmp_link q8 q2 q16 q13 (@tall _ instBigReceipt) q34
                                   have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl)
                                   have q37 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q36)
                                   let q39 := Q 509999999
                                   have q40 := @Iff.mp _ (¬Tropic.Cmp q8 q39 q16 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                   have q41 := Tropic.Mag.ofUnit _ _ q39 _ (Tropic.Mag.negUnit _ _ _ q36)
                                   have q44 := fun (q42 : Tropic.Good q8 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q42)
                                   have q49 := fun (q38 : Tropic.Cmp q8 q9 q17 q13) => have q45 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 16 q17 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) q38 q44
                                     (Tropic.Mag.twoMark q8 q39) :); have q46 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q20 16 q17 27 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q41 _ q45) (@Tropic.checked q8 q20 _ 27 rfl rfl) :);
                                     have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 15 q16 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) (@tall _ instBigReceipt) q34 q46 :);
                                     have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 15 q16 27 rfl rfl) q40 q35 _ q47 (@Tropic.checked q8 q20 _ 27 rfl rfl) :);
                                     (Tropic.Mag.finish _ _ q48 :)
                                   have q50 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q8 q20 16 q17 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 17 q2 27 rfl rfl) (Tropic.Step.cost_ub _ _ q49) q44 (Tropic.Mag.twoMark q8 (Scale.v G))
                                   have q52 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q8 q20 _ (@Tropic.Lin.rscale q8 q20 _ _ (@Tropic.spot_intro q8 q20 18 _ 27 rfl rfl) q13 _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) 1 2
                                     (@Tropic.Op.castRow q8 2)) _ (@Tropic.Lin.radd q8 q20 q19 _ (@Tropic.spot_intro q8 q20 19 q19 27 rfl rfl) q2 _ (Tropic.spot_intro q8 q20 17 q2 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 18 _ 27 rfl rfl)
                                     (@Tropic.Op.subRow q8 _ q2)))
                                   have q54 := @Iff.mp _ (Tropic.Good q8 true true q19) (Tropic.Op.leSub q8 2 q2) (Scale.two_le (SlackS 600000000))
                                   have q55 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q20 19 q19 27 rfl rfl) q54
                                   have q58 := fun (q51 : ¬Tropic.Promo q8 true q13 q2) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 17 q2 27 rfl rfl) q51 :); have q56 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) q55 :);
                                     (Tropic.Lin.finish q8 q20 true q13 true (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                        (Tropic.Pack.spot (Nat.pow 27 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 19))
                                        (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 27 19))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q56) 1 (@Tropic.checked q8 q20 _ 27 rfl rfl) (Tropic.Step.pos_one q8) :)
                                   have q59 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58)
                                   have q65 := Tropic.Mag.ofUnit _ _ q39 _ q36
                                   have q67 := fun (q60 : Tropic.Cmp q8 q9 (Tropic.Step.cost q8 q16) q13) => have q61 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.weak q8 q20 q39 q9 _ _ (@Tropic.spot_intro q8 q20 14 _ 27 rfl rfl) q13 _
                                     (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) q60 (@Tropic.Step.cmp_link q8 q9 q16 _ (@Tropic.Step.cost_lb q8 q16) q34) (Tropic.Mag.twoMark q8 q39)) :); have q62 := (Tropic.Mag.forceMark _ _ _ _ _
                                     (@Tropic.spot_intro q8 q20 14 _ 27 rfl rfl) _ q61 (@Tropic.checked q8 q20 _ 27 rfl rfl) :); have q63 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 14 _ 27 rfl rfl) q62 :);
                                     have q64 := (Tropic.Mag.plus _ _ _ _ q63 _ (@Tropic.Mag.weak q8 q20 q39 q9 q16 _ (Tropic.spot_intro q8 q20 15 q16 27 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 14 _ 27 rfl rfl)
                                     (@Tropic.Step.cost_lb q8 q16) q34 (Tropic.Mag.twoMark q8 q39)) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) _ _
                                     (Tropic.spot_intro q8 q20 15 q16 27 rfl rfl) q40 q35 _ (Tropic.Mag.plus _ _ _ _ q65 _ q64) (@Tropic.checked q8 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :)
                                   have q68 := Tropic.Mag.weak _ _ _ q9 _ _ (@Tropic.spot_intro q8 q20 14 _ 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 15 q16 27 rfl rfl) (Tropic.Step.cost_ub _ _ q67) (@Tropic.Step.cmp_link q8 q9 q16 _
                                     (@Tropic.Step.cost_lb q8 q16) q34) (Tropic.Mag.twoMark q8 (Scale.v G))
                                   have q69 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 15 q16 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) (@tall _ qi1) q34 (Tropic.Mag.rootMark q8 (Scale.v G))
                                   have q70 := Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q68 _ q69)
                                   have q71 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 q20 14 _ 27 rfl rfl) _ q70 (@Tropic.checked q8 q20 _ 27 rfl rfl)
                                   have q72 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 17 q2 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) (@And.left _ _ (@SlackS_cmp _))
                                     (Tropic.Step.cmp_link _ q9 _ _ q59 q35) q71
                                   have q73 := Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q50 _ q72)
                                   have q74 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q20 16 q17 27 rfl rfl) _ q73 (@Tropic.checked q8 q20 _ 27 rfl rfl)
                                   have q77 := fun (q31 : ¬Tropic.Cmp q8 (Scale.v G) (row i) q13) => have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 10 (row i) 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl)
                                     (row_mod i) (Tropic.Step.cmp_z _ _ _ _ q31) q74 :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 10
                                     (row i) 27 rfl rfl) q31 q35 _ q75 (@Tropic.checked q8 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :)
                                   have q78 := Tropic.Op.impApp _ _ (@Scale.res_approx G (row i)) (Classical.byContradiction q77)
                                   have q79 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q14) (@Iff.refl _) q78
                                   have q90 := fun (q88 : ¬Tropic.Cmp q8 (Scale.v G) (col i) q13) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q8 q20 _ _ q13 _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 12
                                     (col i) 27 rfl rfl) q88 q35 _ (@Tropic.Mag.weak q8 q20 _ q2 _ _ (Tropic.spot_intro q8 q20 12 (col i) 27 rfl rfl) q13 _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) (@col_mod i)
                                     (@Tropic.Step.cmp_z q8 _ _ q13 q88) q74) (@Tropic.checked q8 q20 _ 27 rfl rfl))
                                   have q91 := Tropic.Op.impApp _ _ (@Scale.res_approx G (col i)) (Classical.byContradiction q90)
                                   have q92 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q13 q15) (@Iff.refl _) q91
                                   have q107 := fun (q1 : ¬AlmostEq q2 q4 q5) => have q81 := (fun (q80 : ¬Tropic.Cmp q8 q2 q13 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q80) :); have q82 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q81) q35 :); have q84 := (fun (q30 : Tropic.Cmp q8 q9 q10 q14) => have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 9 q14 27 rfl rfl) _ _
                                     (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) q79 (Tropic.Step.cmp_link _ _ _ _ q30 q82) _ (@Tropic.Mag.plus q8 q20 _ _ (@Tropic.Mag.weak q8 q20 _ q2 q13 _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) q10 _
                                     (@Tropic.spot_intro q8 q20 2 q10 27 rfl rfl) (Classical.byContradiction q81) q35 q74) _ (@Tropic.Mag.weak q8 q20 _ q9 q10 _ (@Tropic.spot_intro q8 q20 2 q10 27 rfl rfl) q14 _
                                     (Tropic.spot_intro q8 q20 9 q14 27 rfl rfl) q30 q82 (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :);
                                     have q85 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q20 9 q14 27 rfl rfl) q84 :); have q86 := (Tropic.Lin.plus q8 q20 false q10 (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                     (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Lin.ofZero _ _ false q10 _ q29) (Tropic.Pack.spot (Nat.pow 27 9)) q85 :); have q94 := (fun
                                     (q87 : Tropic.Cmp q8 q9 q10 q15) => have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 11 q15 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) q92
                                     (Tropic.Step.cmp_link _ _ _ _ q87 q82) _ (@Tropic.Mag.plus q8 q20 _ _ (@Tropic.Mag.weak q8 q20 _ q2 q13 _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) q10 _ (@Tropic.spot_intro q8 q20 2 q10 27 rfl rfl)
                                     (Classical.byContradiction q81) q35 q74) _ (@Tropic.Mag.weak q8 q20 _ q9 q10 _ (@Tropic.spot_intro q8 q20 2 q10 27 rfl rfl) q15 _ (Tropic.spot_intro q8 q20 11 q15 27 rfl rfl) q87 q82
                                     (Tropic.Mag.twoMark q8 (Scale.v G)))) (@Tropic.checked q8 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :); have q95 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                     (Tropic.spot_intro q8 q20 11 q15 27 rfl rfl) q94 :); have q98 := (fun (q96 : Tropic.Cmp q8 q9 q10 (row i - q12)) => have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (@Tropic.spot_intro q8 q20 13 _ 27 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ _) (row_mod i)))
                                     (@Tropic.Step.cmp_link q8 q9 q10 _ q96 q82) _ (@Tropic.Mag.plus q8 q20 q2 _ (@Tropic.Mag.weak q8 q20 q2 q2 q13 _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) q10 _
                                     (@Tropic.spot_intro q8 q20 2 q10 27 rfl rfl) (Classical.byContradiction q81) q35 (@Tropic.Mag.rootMark q8 q2)) _ (@Tropic.Mag.weak q8 q20 q2 q9 q10 _ (@Tropic.spot_intro q8 q20 2 q10 27 rfl rfl) _ _
                                     (@Tropic.spot_intro q8 q20 13 _ 27 rfl rfl) q96 q82 (@Tropic.Mag.twoMark q8 q2))) (@Tropic.checked q8 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :) :);
                                     have q99 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q8 q20 13 _ 27 rfl rfl) q98 :); have q104 := (fun (q6 : ¬Tropic.Cmp q8 q9 q10 (col i - q11)) =>
                                     have q100 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q8 q20 0 _ 27 rfl rfl) q6 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) q99
                                     (Tropic.Pack.spot (Nat.pow 27 0)) q100 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q95 _ q101 :); (Tropic.Lin.finish q8 q20 false q10 true
                                     (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro q8 _ 2 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
                                     (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot
                                     (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 13)) (Tropic.Pack.spot (Nat.pow 27 8)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 27 12)))))))) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 27 13))) (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q86 _ q102) 0 (@Tropic.checked q8 q20 _ 27 rfl rfl) q82 :) :); have q105 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q104) q82 :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                     (@Tropic.Op.impApp _ _ (@Scale.res_approx _ _) (@col_mod i))) q105 _ (@Tropic.Mag.plus q8 q20 q2 _ (@Tropic.Mag.weak q8 q20 q2 q2 q13 _ (Tropic.spot_intro q8 q20 1 q13 27 rfl rfl) q10 _
                                     (@Tropic.spot_intro q8 q20 2 q10 27 rfl rfl) (Classical.byContradiction q81) q35 (@Tropic.Mag.rootMark q8 q2)) _ (@Tropic.Mag.weak q8 q20 q2 q9 q10 _ (@Tropic.spot_intro q8 q20 2 q10 27 rfl rfl) _ _
                                     (@Tropic.spot_intro q8 q20 0 _ 27 rfl rfl) (Classical.byContradiction q104) q82 (@Tropic.Mag.twoMark q8 q2))) (@Tropic.checked q8 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q106 :)
                                   exact Classical.byContradiction q107))

set_option maxHeartbeats 4000000 in
theorem cross {I : NSA.Obj.{0}} [Testable I] (μ : HMeasure I)
    [HMeasure.SlimSupport μ] [G.ModMass μ] [receipt.ModMass μ]
    {f : I → G.R} {g : I → receipt.R} (l : Legal f)
    (h : ∀ i, (f i).val =ₐ[receipt.v] (g i).val) :
    (reval μ f).val =ₐ[receipt.v] (reval μ g).val := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5
   let q4 := Scale.v receipt
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.one q10
   let q14 := Tropic.Step.two q10
   let q17 := Tropic.Step.cost q10 q4
   let q18 := Slack 600000000
   let q19 := Tropic.Step.cost q10 q18
   let q20 := Tropic.fork q10 7 (fun h => q17) fun h => q19
   have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q22 := Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => q18) fun h => q4) (Tropic.fork q10 11 (fun h => 2) fun h => Tropic.Op.sub q10 2 q4)
   have q39 := fun (q37 : Tropic.Good q10 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q10 true true q18) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q18) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q10 q18 true q37)
   have q40 := Tropic.Step.cmp_link q10 q4 q18 q11 (@tall _ instBigReceipt) q39
   have q47 := fun (q45 : Tropic.Good q10 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q45)
   have q59 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 2 q4)) (Tropic.Op.leSub q10 2 q4) (Scale.two_le (SlackS 600000000))
   have q65 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 509999999) q18 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have q67 := Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.cost_lb q10 q18) q39
   let q96 := Scale.R.val (reval μ f) - Scale.R.val (reval μ g)
   have q150 : (∀ (q1 : NSA.Obj.El (Arr I (fixed ℝ))), (∀ (i : NSA.Obj.El I), AlmostEq (Scale.v G) (ieval q1 i) (Scale.R.val (f i))) → AlmostEq q4 (Scale.R.val (reval μ f)) (Scale.R.val (reval μ g))) := fun (q1 : NSA.Obj.El (Arr I
     (fixed ℝ))) (q2 : ∀ (i : NSA.Obj.El I), AlmostEq (Scale.v G) (ieval q1 i) (Scale.R.val (f i))) => have q6 := (fun (q5 : Probe) => @legal_ieval_const I (fixed ℝ) q1 q5 :);
     have q93 : (∀ (q7 : NSA.Obj.El I), AlmostEq q4 (ieval q1 q7) (Scale.R.val (g q7))) := (fun (q7 : NSA.Obj.El I) => have q12 := (@Iff.mp _ (¬Tropic.Cmp q10 q4 q11 (Scale.R.val (f q7) - Scale.R.val (g q7))) (@Iff.refl _) (h q7) :);
     let q15 := (ieval q1 q7 - Scale.R.val (g q7) :); have q16 := (Tropic.Op.subRow q10 (ieval q1 q7) (Scale.R.val (f q7)) :);
     let q23 : (Tropic.Basis q10) := (({ base := 13, env := Tropic.fork q10 5 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => Scale.R.val (f q7) - Scale.R.val (g q7)) (Tropic.fork q10 1 (fun h => q11) fun h => q15)) (Tropic.fork q10 3
                                           (fun h => Scale.R.val (g q7)) (Tropic.fork q10 4 (fun h => ieval q1 q7) fun h => ieval q1 q7 - Scale.R.val (f q7)))) (Tropic.fork q10 8 (Tropic.fork q10 6 (fun h => Scale.R.val
     (f q7)) q20) q22) } : (Tropic.Basis q10)) :); have q24 := (Tropic.spot_intro q10 q23 5 (ieval q1 q7 - Scale.R.val (f q7)) 13 rfl rfl :); have q25 := (Tropic.spot_intro q10 q23 6 (Scale.R.val (f q7)) 13 rfl rfl :);
     have q26 := (Tropic.spot_intro q10 q23 4 (ieval q1 q7) 13 rfl rfl :); have q27 := (Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q26 q16) :); have q28 := (Tropic.spot_intro q10 q23 0 (Scale.R.val (f q7) - Scale.R.val
     (g q7)) 13 rfl rfl :); have q29 := (Tropic.spot_intro q10 q23 3 (Scale.R.val (g q7)) 13 rfl rfl :); have q30 := (Tropic.Op.subRow q10 (Scale.R.val (f q7)) (Scale.R.val (g q7)) :); have q31 := (Tropic.Lin.rzNeg _ _ _
     (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q25 q30) :); have q32 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ q15 _ (@Tropic.spot_intro q10 _ 2 q15 13 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 13 rfl rfl) _ _
     (@Tropic.spot_intro q10 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q10 _ _)) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q31) :); have q34 := (@Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q11 (ieval q1 q7 - Scale.R.val (f q7))) (@Iff.refl _) (q2 q7) :);
     have q42 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) :); have q43 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q42) :); have q56 := (Tropic.Lin.ofZero _ _ true q11 _
     (@Tropic.Lin.rzPlus q10 q23 _ (@Tropic.Lin.rscale q10 q23 _ _ (@Tropic.spot_intro q10 q23 11 _ 13 rfl rfl) q11 _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) 1 2 (@Tropic.Op.castRow q10 2)) _ (@Tropic.Lin.radd q10 q23 _ _
     (@Tropic.spot_intro q10 q23 12 _ 13 rfl rfl) q4 _ (Tropic.spot_intro q10 q23 10 q4 13 rfl rfl) _ _ (@Tropic.spot_intro q10 q23 11 _ 13 rfl rfl) (@Tropic.Op.subRow q10 _ q4))) :); have q58 := (Tropic.spot_intro q10 q23 12
     (Tropic.Op.sub q10 2 q4) 13 rfl rfl :); have q62 := (fun (q55 : ¬Tropic.Promo q10 true q11 q4) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q23 10 q4 13 rfl rfl) q55 :); have q60 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q58 q59) :); (Tropic.Lin.finish q10 q23 true q11 true (Tropic.Pack.spot (Nat.pow 13 1))
     (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2)))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q60) 1 (@Tropic.checked q10 q23 _ 13 rfl rfl) (Tropic.Step.pos_one q10) :) :); have q63 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q62) :); have q66 := (Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ q42) :); have q71 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q10 q23 9 q18 13 rfl rfl) _ _
     (Tropic.spot_intro q10 q23 8 q19 13 rfl rfl) (Tropic.Step.cost_lb q10 q18) q39 (Tropic.Mag.twoMark q10 (Q 509999999)) :); have q72 := (Tropic.Mag.ofUnit _ _ (Q 509999999) _ q42 :); have q75 := (fun (q64 : Tropic.Cmp q10 q14 q19 q11) =>
     have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 8 q19 13 rfl rfl) _ _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) q64 q67 (Tropic.Mag.twoMark q10 (Q 509999999)) :); have q69 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q10 q23 8 q19 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q66 _ q68) (@Tropic.checked q10 q23 _ 13 rfl rfl) :); have q70 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q23 8 q19 13 rfl rfl) q69 :);
     have q73 := (Tropic.Mag.plus _ _ _ _ q70 _ q71 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q10 q23 9 q18 13 rfl rfl) q65 q40 _ (Tropic.Mag.plus _ _ _ _ q72 _ q73)
     (@Tropic.checked q10 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q74 :) :); have q76 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q10 q23 8 q19 13 rfl rfl) _ _ (Tropic.spot_intro q10 q23 9 q18 13 rfl rfl)
     (Tropic.Step.cost_ub _ _ q75) q67 (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 9 q18 13 rfl rfl) _ _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) (@tall _ qi1) q39
     (Tropic.Mag.rootMark q10 (Scale.v G)) :); have q78 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q76 _ q77) :); have q79 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q23 8 q19 13 rfl rfl) _ q78
     (@Tropic.checked q10 q23 _ 13 rfl rfl) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 10 q4 13 rfl rfl) _ _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) (@And.left _ _ (@SlackS_cmp _))
     (Tropic.Step.cmp_link _ q14 _ _ q63 q40) q79 :); have q92 := (fun (q8 : ¬AlmostEq q4 (ieval q1 q7) (Scale.R.val (g q7))) => have q36 := (fun (q35 : ¬Tropic.Cmp q10 q4 q11 q15) => q8 (@Iff.mpr _ _ (@Iff.refl _) q35) :);
     have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) q40 :); have q85 := (fun (q33 : Tropic.Cmp q10 q14 q15 (ieval q1 q7 - Scale.R.val (f q7))) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 2 q15 13 rfl rfl) _ _ q24 q33 q41 (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q53 := (fun (q44 : Tropic.Cmp q10 q14 q17 q11) => have q48 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q23 7 q17 13 rfl rfl) _ _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) q44 q47 (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q49 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q23 7 q17 13 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q43 _ q48) (@Tropic.checked q10 q23 _ 13 rfl rfl) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q10 q23 2 q15 13 rfl rfl)
     (Classical.byContradiction q36) q40 q49 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) q34 (Tropic.Step.cmp_link _ _ _ _ q33 q41) _ (Tropic.Mag.plus _ _ _ _ q50 _ q51)
     (@Tropic.checked q10 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q10 q23 7 q17 13 rfl rfl) _ _ (Tropic.spot_intro q10 q23 10 q4 13 rfl rfl)
     (Tropic.Step.cost_ub _ _ q53) q47 (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q81 := (Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q54 _ q80) :); have q82 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q10 q23 7 q17 13 rfl rfl) _ q81 (@Tropic.checked q10 q23 _ 13 rfl rfl) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q10 q23 2 q15 13 rfl rfl)
     (Classical.byContradiction q36) q40 q82 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) q34 (Tropic.Step.cmp_link _ _ _ _ q33 q41) _ (Tropic.Mag.plus _ _ _ _ q83 _ q51)
     (@Tropic.checked q10 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q89 := (fun (q13 : ¬Tropic.Cmp q10 q14 q15 (Scale.R.val (f q7) - Scale.R.val (g q7))) => have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 13 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q24 q85) (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q28 q13) :); have q87 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q15 _ q32) _ q86 :); (Tropic.Lin.finish q10 q23 false q15 false (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q10 _ 2 q15 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0)))) q87 0 (@Tropic.checked q10 q23 _ 13 rfl rfl) q41 :) :);
     have q90 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q41 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q12 q90 _
     (@Tropic.Mag.plus q10 q23 q4 _ (@Tropic.Mag.weak q10 q23 q4 q4 q11 _ (Tropic.spot_intro q10 q23 1 q11 13 rfl rfl) q15 _ (Tropic.spot_intro q10 q23 2 q15 13 rfl rfl) (Classical.byContradiction q36) q40 (@Tropic.Mag.rootMark q10 q4)) _
     (@Tropic.Mag.weak q10 q23 q4 q14 q15 _ (Tropic.spot_intro q10 q23 2 q15 13 rfl rfl) _ _ q28 (Classical.byContradiction q89) q41 (@Tropic.Mag.twoMark q10 q4))) (@Tropic.checked q10 q23 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :) :);
     (Classical.byContradiction q92 :) :); have q94 := (@Iff.mp _ (¬Tropic.Cmp q10 q4 q11 (heval μ (ieval q1) - Scale.R.val (reval μ g))) (@Iff.refl _) (@reval_approx _ _ _ qi3 qi5 _ _ q6 q93) :); have q97 := (Tropic.Op.subRow q10 (heval μ
     (ieval q1)) (Scale.R.val (reval μ f)) :); let q98 : (Tropic.Basis q10) := (({ base := 13, env := Tropic.fork q10 5 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => heval μ (ieval q1) - Scale.R.val (reval μ g)) (Tropic.fork q10 1
                                                                                     (fun h => q11) fun h => q96)) (Tropic.fork q10 3 (fun h => Scale.R.val (reval μ g)) (Tropic.fork q10 4 (fun h => Scale.R.val (reval μ f)) fun h => heval μ
                                                                                     (ieval q1) - Scale.R.val (reval μ f)))) (Tropic.fork q10 8 (Tropic.fork q10 6 (fun h => heval μ (ieval q1)) q20) q22) } : (Tropic.Basis q10)) :);
     have q99 := (Tropic.spot_intro q10 q98 5 (heval μ (ieval q1) - Scale.R.val (reval μ f)) 13 rfl rfl :); have q100 := (Tropic.spot_intro q10 q98 4 (Scale.R.val (reval μ f)) 13 rfl rfl :); have q101 := (Tropic.spot_intro q10 q98 6
     (heval μ (ieval q1)) 13 rfl rfl :); have q102 := (Tropic.Lin.radd _ _ _ _ q99 _ _ q100 _ _ q101 q97 :); have q103 := (Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q10 q98 _ _ (@Tropic.spot_intro q10 q98 0 _ 13 rfl rfl) _ _
     (@Tropic.spot_intro q10 q98 3 _ 13 rfl rfl) _ _ q101 (@Tropic.Op.subRow q10 _ _)) :); have q104 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 _ q96 _ (@Tropic.spot_intro q10 _ 2 q96 13 rfl rfl) _ _
     (@Tropic.spot_intro q10 _ 3 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q10 _ _)) _ (Tropic.Lin.rzPlus _ _ _ q102 _ q103) :); have q109 := (Tropic.Mag.ofOne _ _ _
     (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) :); have q110 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q109) :); have q118 := (Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q10 q98 _
     (@Tropic.Lin.rscale q10 q98 _ _ (@Tropic.spot_intro q10 q98 11 _ 13 rfl rfl) q11 _ (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) 1 2 (@Tropic.Op.castRow q10 2)) _ (@Tropic.Lin.radd q10 q98 _ _
     (@Tropic.spot_intro q10 q98 12 _ 13 rfl rfl) q4 _ (Tropic.spot_intro q10 q98 10 q4 13 rfl rfl) _ _ (@Tropic.spot_intro q10 q98 11 _ 13 rfl rfl) (@Tropic.Op.subRow q10 _ q4))) :); have q122 := (fun
     (q117 : ¬Tropic.Promo q10 true q11 q4) => have q119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q98 10 q4 13 rfl rfl) q117 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 10))) q119 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) (@Tropic.Lin.ofGood q10 q98 _ q11 _ _ _ (@Tropic.spot_intro q10 q98 12 _ 13 rfl rfl) q59) :); (Tropic.Lin.finish q10 q98 true q11 true (Tropic.Pack.spot
     (Nat.pow 13 1)) (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))))) (Tropic.Lin.plus _ _ _ _ _ q118 _ q120) 1 (@Tropic.checked q10 q98 _ 13 rfl rfl) (Tropic.Step.pos_one q10) :) :);
     have q123 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122) :); have q126 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q10 q98 9 q18 13 rfl rfl) _ _ (Tropic.spot_intro q10 q98 8 q19 13 rfl rfl)
     (Tropic.Step.cost_lb q10 q18) q39 (Tropic.Mag.twoMark q10 (Q 509999999)) :); have q127 := (Tropic.Mag.ofUnit _ _ (Q 509999999) _ q109 :); have q130 := (fun (q124 : Tropic.Cmp q10 q14 q19 q11) =>
     have q125 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q98 8 q19 13 rfl rfl) (@Tropic.Mag.forceMark q10 q98 _ q18 _ (Tropic.spot_intro q10 q98 8 q19 13 rfl rfl) _ (@Tropic.Mag.plus q10 q98 _ _ (@Tropic.Mag.ofUnit q10 q98 _ _
     (Tropic.Mag.negUnit _ _ _ q109)) _ (@Tropic.Mag.weak q10 q98 _ q14 q19 _ (Tropic.spot_intro q10 q98 8 q19 13 rfl rfl) q11 _ (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) q124 q67 (Tropic.Mag.twoMark q10 (Q 509999999))))
     (@Tropic.checked q10 q98 _ 13 rfl rfl)) :); have q128 := (Tropic.Mag.plus _ _ _ _ q125 _ q126 :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) _ _
     (Tropic.spot_intro q10 q98 9 q18 13 rfl rfl) q65 q40 _ (Tropic.Mag.plus _ _ _ _ q127 _ q128) (@Tropic.checked q10 q98 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q129 :) :); have q131 := (Tropic.Mag.weak _ _ _ q14 _ _
     (Tropic.spot_intro q10 q98 8 q19 13 rfl rfl) _ _ (Tropic.spot_intro q10 q98 9 q18 13 rfl rfl) (Tropic.Step.cost_ub _ _ q130) q67 (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q98 9 q18 13 rfl rfl) _ _ (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) (@tall _ qi1) q39 (Tropic.Mag.rootMark q10 (Scale.v G)) :); have q133 := (Tropic.Mag.plus _ _ _ _ q110 _
     (Tropic.Mag.plus _ _ _ _ q131 _ q132) :); have q134 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q10 q98 8 q19 13 rfl rfl) _ q133 (@Tropic.checked q10 q98 _ 13 rfl rfl) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q98 10 q4 13 rfl rfl) _ _ (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q14 _ _ q123 q40) q134 :); have q149 := (fun (q3 : ¬AlmostEq q4 (Scale.R.val
     (reval μ f)) (Scale.R.val (reval μ g))) => have q107 := (fun (q106 : ¬Tropic.Cmp q10 q4 q11 q96) => q3 (@Iff.mpr _ _ (@Iff.refl _) q106) :); have q108 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107) q40 :);
     have q141 := (fun (q105 : Tropic.Cmp q10 q14 q96 (heval μ (ieval q1) - Scale.R.val (reval μ f))) => have q115 := (fun (q111 : Tropic.Cmp q10 q14 q17 q11) => have q112 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q10 q98 2 q96 13 rfl rfl) (Classical.byContradiction q107) q40 (@Tropic.Mag.forceMark q10 q98 _ q4 _ (Tropic.spot_intro q10 q98 7 q17 13 rfl rfl) _
     (@Tropic.Mag.plus q10 q98 _ _ q110 _ (@Tropic.Mag.weak q10 q98 _ q14 q17 _ (Tropic.spot_intro q10 q98 7 q17 13 rfl rfl) q11 _ (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) q111 q47 (Tropic.Mag.twoMark q10 (Scale.v G))))
     (@Tropic.checked q10 q98 _ 13 rfl rfl)) :); have q113 := (Tropic.Mag.plus _ _ _ _ q112 _ (@Tropic.Mag.weak q10 q98 _ q14 q96 _ (Tropic.spot_intro q10 q98 2 q96 13 rfl rfl) _ _ q99 q105 q108 (Tropic.Mag.twoMark q10 (Scale.v G))) :);
     have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ q99 _ _ (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@reval_approx I G μ qi3 qi4 f _ q6 q2)) (Tropic.Step.cmp_link _ _ _ _ q105 q108) _ q113
     (@Tropic.checked q10 q98 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :) :); have q116 := (Tropic.Mag.weak _ _ _ q14 _ _ (Tropic.spot_intro q10 q98 7 q17 13 rfl rfl) _ _ (Tropic.spot_intro q10 q98 10 q4 13 rfl rfl)
     (Tropic.Step.cost_ub _ _ q115) q47 (Tropic.Mag.twoMark q10 (Scale.v G)) :); have q136 := (Tropic.Mag.plus _ _ _ _ q110 _ (Tropic.Mag.plus _ _ _ _ q116 _ q135) :); have q137 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q10 q98 7 q17 13 rfl rfl) _ q136 (@Tropic.checked q10 q98 _ 13 rfl rfl) :); have q138 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) _ _ (Tropic.spot_intro q10 q98 2 q96 13 rfl rfl)
     (Classical.byContradiction q107) q40 q137 :); have q139 := (Tropic.Mag.plus _ _ _ _ q138 _ (@Tropic.Mag.weak q10 q98 _ q14 q96 _ (Tropic.spot_intro q10 q98 2 q96 13 rfl rfl) _ _ q99 q105 q108 (Tropic.Mag.twoMark q10 (Scale.v G))) :);
     have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ q99 _ _ (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@reval_approx I G μ qi3 qi4 f _ q6 q2)) (Tropic.Step.cmp_link _ _ _ _ q105 q108) _ q139
     (@Tropic.checked q10 q98 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q140 :) :); have q146 := (fun (q95 : ¬Tropic.Cmp q10 q14 q96 (heval μ (ieval q1) - Scale.R.val (reval μ g))) => have q142 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (@Tropic.spot_intro q10 q98 0 _ 13 rfl rfl) q95 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q99 q141) (Tropic.Pack.spot
     (Nat.pow 13 0)) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q96 _ q104) _ q143 :); (Tropic.Lin.finish q10 q98 false q96 false (Tropic.Pack.spot (Nat.pow 13 2))
     (@Tropic.spot_intro q10 _ 2 q96 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot
     (Nat.pow 13 0)))) q144 0 (@Tropic.checked q10 q98 _ 13 rfl rfl) q108 :) :); have q147 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q146) q108 :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q94 q147 _ (@Tropic.Mag.plus q10 q98 q4 _ (@Tropic.Mag.weak q10 q98 q4 q4 q11 _ (Tropic.spot_intro q10 q98 1 q11 13 rfl rfl) q96 _
     (Tropic.spot_intro q10 q98 2 q96 13 rfl rfl) (Classical.byContradiction q107) q40 (@Tropic.Mag.rootMark q10 q4)) _ (@Tropic.Mag.weak q10 q98 q4 q14 q96 _ (Tropic.spot_intro q10 q98 2 q96 13 rfl rfl) _ _
     (@Tropic.spot_intro q10 q98 0 _ 13 rfl rfl) (Classical.byContradiction q146) q108 (@Tropic.Mag.twoMark q10 q4))) (@Tropic.checked q10 q98 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :) :); (Classical.byContradiction q149 :)
   exact @Exists.casesOn _ _ (fun x => AlmostEq q4 (Scale.R.val (reval μ f)) (Scale.R.val (reval μ g))) (@Legal.approxRes _ _ qi2 _ l) q150)

variable {k' : HX.Sig receipt} {C' : HX receipt k'} {W : C'.Obj}

theorem cross_hear (hx : X.On (grid G)) (hy : Y.On (grid G))
    {X' Y' : W.Flag} (gx : X'.On (grid receipt)) (gy : Y'.On (grid receipt))
    (h : ∀ a b, (both X Y a b).val =ₐ[receipt.v] (both X' Y' a b).val)
    (b a) :
    (hear b (sound G a) X Y / V.dim).val =ₐ[receipt.v]
      (hear b (sound receipt a) X' Y' / W.dim).val := by
  have t (i) : (portion X Y i).val =ₐ[receipt.v] (portion X' Y' i).val := by
    unfold portion
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.v receipt
     let q3 := after (row i)
     let q4 := after (col i)
     let q5 := both X Y q3 q4
     let q6 := both X Y q3 (col i) + both X Y (row i) q4 - q5
     let q7 := Scale.R.val (both X Y (row i) (col i) - q6)
     let q8 := both X' Y' q3 q4
     let q9 := both X' Y' q3 (col i) + both X' Y' (row i) q4 - q8
     let q10 := Scale.R.val (both X' Y' (row i) (col i) - q9)
     have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
     let q13 := Tropic.Step.one q12
     let q14 := Scale.R.val q5 - Scale.R.val q8
     have q15 := @Iff.mp _ (¬Tropic.Cmp q12 q2 q13 q14) (@Iff.refl _) (h q3 q4)
     let q17 := Tropic.Step.two q12
     let q18 := q7 - q10
     let q19 := Scale.R.val (both X Y q3 (col i))
     let q20 := Scale.R.val (both X Y (row i) q4)
     let q21 := q19 + q20
     let q22 := Scale.R.val (both X Y (row i) (col i))
     let q23 := q22 - Scale.R.val q6
     let q24 := Scale.R.val (both X' Y' q3 (col i))
     let q25 := Scale.R.val (both X' Y' (row i) q4)
     let q26 := q24 + q25
     let q27 := Scale.R.val (both X' Y' (row i) (col i))
     let q28 := q27 - Scale.R.val q9
     let q29 := q22 - q27
     let q30 := q19 - q24
     let q31 := q20 - q25
     let q32 : (Tropic.Basis q12) := { base := 39, env := Tropic.fork q12 9 (Tropic.fork q12 4 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q14) fun h => q13) (Tropic.fork q12 2 (fun h => q18) (Tropic.fork q12 3 (fun h => q19) fun h =>
                                         q20))) (Tropic.fork q12 6 (Tropic.fork q12 5 (fun h => q21) fun h => Scale.R.val (both X Y q3 (col i) + both X Y (row i) q4) - Scale.R.val q5) (Tropic.fork q12 7 (fun h => Scale.R.val q5)
                                         (Tropic.fork q12 8 (fun h => q23) fun h => q22)))) (Tropic.fork q12 14 (Tropic.fork q12 11 (Tropic.fork q12 10 (fun h => q24) fun h => q25) (Tropic.fork q12 12 (fun h => q26) (Tropic.fork q12 13
       (fun h => Scale.R.val (both X' Y' q3 (col i) + both X' Y' (row i) q4) - Scale.R.val q8) fun h => Scale.R.val q8))) (Tropic.fork q12 16 (Tropic.fork q12 15 (fun h => q28) fun h => q27) (Tropic.fork q12 17 (fun h => q29)
       (Tropic.fork q12 18 (fun h => q30) fun h => q31)))) }
     have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q32 3 q19 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 4 q20 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 5 q21 39 rfl rfl) (@Eq.refl (Hy ℝ) q21)
     have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q12 q32 _ _ (@Tropic.spot_intro q12 q32 6 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 7 _ 39 rfl rfl) q21 _ (Tropic.spot_intro q12 q32 5 q21 39 rfl rfl)
       (@Tropic.Op.subRow q12 q21 _))
     have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q32 10 q24 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 11 q25 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 12 q26 39 rfl rfl) (@Eq.refl (Hy ℝ) q26)
     have q36 := Tropic.Lin.rzNeg q12 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) q35
     have q37 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q12 q32 13 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 14 _ 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 12 q26 39 rfl rfl) (@Tropic.Op.subRow q12 q26 _)
     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q32 q23 _ (@Tropic.spot_intro q12 q32 8 q23 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 6 _ 39 rfl rfl) q22 _ (@Tropic.spot_intro q12 q32 9 q22 39 rfl rfl)
       (@Tropic.Op.subRow q12 q22 _)) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
     have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34) _ q38
     have q40 := Tropic.Lin.radd q12 q32 q18 (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q12 q32 2 q18 39 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.spot_intro q12 q32 15 q28 39 rfl rfl) q23 (Tropic.Pack.spot
       (Nat.pow 39 8)) (Tropic.spot_intro q12 q32 8 q23 39 rfl rfl) (Tropic.Op.subRow q12 q23 q28)
     have q41 := Tropic.Lin.radd q12 q32 q29 (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.spot_intro q12 q32 17 q29 39 rfl rfl) q27 (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.spot_intro q12 q32 16 q27 39 rfl rfl) q22 (Tropic.Pack.spot
       (Nat.pow 39 9)) (Tropic.spot_intro q12 q32 9 q22 39 rfl rfl) (Tropic.Op.subRow q12 q22 q27)
     have q42 := Tropic.Lin.rzNeg q12 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) q41
     have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q32 _ (@Tropic.Lin.radd q12 q32 q28 _ (@Tropic.spot_intro q12 q32 15 q28 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 13 _ 39 rfl rfl) q27 _
       (@Tropic.spot_intro q12 q32 16 q27 39 rfl rfl) (@Tropic.Op.subRow q12 q27 _))) _ (Tropic.Lin.rzPlus _ _ _ q40 _ q42)
     have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q32 18 q30 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 10 q24 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 3 q19 39 rfl rfl) (Tropic.Op.subRow q12 q19 q24)
     have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q32 19 q31 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 11 q25 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 4 q20 39 rfl rfl) (Tropic.Op.subRow q12 q20 q25)
     have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q12 q32 _ (@Tropic.Lin.radd q12 q32 q14 _ (@Tropic.spot_intro q12 q32 0 q14 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 14 _ 39 rfl rfl) _ _
       (@Tropic.spot_intro q12 q32 7 _ 39 rfl rfl) (@Tropic.Op.subRow q12 _ _)))
     have q47 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q46)
     have q48 := Tropic.Lin.ofZero _ _ false q18 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q47)
     have q50 := @Iff.mp _ (¬Tropic.Cmp q12 q2 q13 q29) (@Iff.refl _) (h (row i) (col i))
     let q54 := Slack 600000000
     have q56 := fun (q53 : Tropic.Good q12 false false q54) => @Iff.mp (0 < q54) (¬Tropic.Good q12 true true q54) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q54) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q12 q54 true q53)
     have q57 := Tropic.Step.cmp_link q12 q2 q54 q13 (@tall _ instBigReceipt) q56
     have q64 := @Iff.mp _ (¬Tropic.Cmp q12 q2 q13 q30) (@Iff.refl _) (h q3 (col i))
     have q69 := @Iff.mp _ (¬Tropic.Cmp q12 q2 q13 q31) (@Iff.refl _) (h (row i) q4)
     have q80 := fun (q1 : ¬AlmostEq q2 q7 q10) => have q52 := (fun (q51 : ¬Tropic.Cmp q12 q2 q13 q18) => q1 (@Iff.mpr _ _ (@Iff.refl _) q51) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q57 :);
       have q60 := (fun (q49 : Tropic.Cmp q12 q17 q18 q29) => have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 17 q29 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 1 q13 39 rfl rfl) q50
       (Tropic.Step.cmp_link _ _ _ _ q49 q58) _ (@Tropic.Mag.plus q12 q32 q2 _ (@Tropic.Mag.weak q12 q32 q2 q2 q13 _ (Tropic.spot_intro q12 q32 1 q13 39 rfl rfl) q18 _ (Tropic.spot_intro q12 q32 2 q18 39 rfl rfl)
       (Classical.byContradiction q52) q57 (@Tropic.Mag.rootMark q12 q2)) _ (@Tropic.Mag.weak q12 q32 q2 q17 q18 _ (Tropic.spot_intro q12 q32 2 q18 39 rfl rfl) q29 _ (Tropic.spot_intro q12 q32 17 q29 39 rfl rfl) q49 q58
       (@Tropic.Mag.twoMark q12 q2))) (@Tropic.checked q12 q32 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q32 17 q29 39 rfl rfl) q60 :);
       have q62 := (Tropic.Lin.plus q12 q32 false q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 14)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 13)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19))
       (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 7))))))))) q48 (Tropic.Pack.spot (Nat.pow 39 17)) q61 :); have q66 := (fun (q63 : Tropic.Cmp q12 q17 q18 q30) => have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q12 q32 18 q30 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 1 q13 39 rfl rfl) q64 (Tropic.Step.cmp_link _ _ _ _ q63 q58) _ (@Tropic.Mag.plus q12 q32 q2 _ (@Tropic.Mag.weak q12 q32 q2 q2 q13 _
       (Tropic.spot_intro q12 q32 1 q13 39 rfl rfl) q18 _ (Tropic.spot_intro q12 q32 2 q18 39 rfl rfl) (Classical.byContradiction q52) q57 (@Tropic.Mag.rootMark q12 q2)) _ (@Tropic.Mag.weak q12 q32 q2 q17 q18 _
       (Tropic.spot_intro q12 q32 2 q18 39 rfl rfl) q30 _ (Tropic.spot_intro q12 q32 18 q30 39 rfl rfl) q63 q58 (@Tropic.Mag.twoMark q12 q2))) (@Tropic.checked q12 q32 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :);
       have q67 := (Tropic.Lin.ofSmall q12 q32 false q18 true q30 (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.spot_intro q12 q32 18 q30 39 rfl rfl) q66 :); have q71 := (fun (q68 : Tropic.Cmp q12 q17 q18 q31) =>
       have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 19 q31 39 rfl rfl) _ _ (Tropic.spot_intro q12 q32 1 q13 39 rfl rfl) q69 (Tropic.Step.cmp_link _ _ _ _ q68 q58) _ (@Tropic.Mag.plus q12 q32 q2 _
       (@Tropic.Mag.weak q12 q32 q2 q2 q13 _ (Tropic.spot_intro q12 q32 1 q13 39 rfl rfl) q18 _ (Tropic.spot_intro q12 q32 2 q18 39 rfl rfl) (Classical.byContradiction q52) q57 (@Tropic.Mag.rootMark q12 q2)) _
       (@Tropic.Mag.weak q12 q32 q2 q17 q18 _ (Tropic.spot_intro q12 q32 2 q18 39 rfl rfl) q31 _ (Tropic.spot_intro q12 q32 19 q31 39 rfl rfl) q68 q58 (@Tropic.Mag.twoMark q12 q2))) (@Tropic.checked q12 q32 _ 39 rfl rfl) :);
       (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Lin.ofSmall q12 q32 false q18 true q31 (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.spot_intro q12 q32 19 q31 39 rfl rfl) q71 :); have q77 := (fun
       (q16 : ¬Tropic.Cmp q12 q17 q18 q14) => have q73 := (Tropic.Lin.ofSmall q12 q32 false q18 false q14 (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.spot_intro q12 q32 0 q14 39 rfl rfl) q16 :); have q74 := (Tropic.Lin.plus q12 q32 false q18
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))) q72 (Tropic.Pack.spot (Nat.pow 39 0)) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) q67 _ q74 :);
       (Tropic.Lin.finish q12 q32 false q18 false (Tropic.Pack.spot (Nat.pow 39 2)) (@Tropic.spot_intro q12 _ 2 q18 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6))
       (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17))
       (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 10)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))))))) (Tropic.Pack.spot (Nat.pow 39 17)))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))) (Tropic.Pack.spot (Nat.pow 39 0))))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q75) 0
       (@Tropic.checked q12 q32 _ 39 rfl rfl) q58 :) :); have q78 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q77) q58 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 39 rfl rfl) _ _
       (@Tropic.spot_intro _ _ 1 _ 39 rfl rfl) q15 q78 _ (@Tropic.Mag.plus q12 q32 q2 _ (@Tropic.Mag.weak q12 q32 q2 q2 q13 _ (Tropic.spot_intro q12 q32 1 q13 39 rfl rfl) q18 _ (Tropic.spot_intro q12 q32 2 q18 39 rfl rfl)
       (Classical.byContradiction q52) q57 (@Tropic.Mag.rootMark q12 q2)) _ (@Tropic.Mag.weak q12 q32 q2 q17 q18 _ (Tropic.spot_intro q12 q32 2 q18 39 rfl rfl) q14 _ (Tropic.spot_intro q12 q32 0 q14 39 rfl rfl)
       (Classical.byContradiction q77) q58 (@Tropic.Mag.twoMark q12 q2))) (@Tropic.checked q12 q32 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :)
     exact Classical.byContradiction q80)
  rw [hear_calc hx hy,hear_calc gx gy]
  apply cross _ (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Plot.app (legal_priceTag J) (legal_auto b J)) (legal_auto a J)) a_1)) (Plot.app (Plot.app (Plot.app (legal_portion J)
    (legal_auto X J)) (legal_auto Y J)) a_1))
  intro i
  have stable : ∀ (x y : G.R) (s t : receipt.R), (x.val =ₐ[receipt.v] s.val) →
      (y.val =ₐ[receipt.v] t.val) → ((x*y).val =ₐ[receipt.v] (s*t).val) := by
    intro x y s u ex ey
    have : receipt.Tiny (x.val*y.val - s.val*u.val) := by
      rw [show x.val*y.val - s.val*u.val =
        (x.val-s.val)*y.val + s.val*(y.val-u.val) by ring]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := Scale.R.val x - Scale.R.val s
       let q3 := q2 * Scale.R.val y
       let q4 := Scale.R.val y - Scale.R.val u
       let q5 := Scale.R.val s * q4
       let q6 := q3 + q5
       have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
       let q11 := Tropic.Step.two q9
       let q12 := Tropic.Step.one q9
       let q13 : (Tropic.Basis q9) := { base := 15, env := Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q4) fun h => q12) (Tropic.fork q9 2 (fun h => Scale.R.val s) fun h => q5)) (Tropic.fork q9 5 (Tropic.fork q9 4
         (fun h => q6) fun h => q3) (Tropic.fork q9 6 (fun h => q2) (Tropic.fork q9 7 (fun h => Scale.R.val y) fun h => Scale.R.val u))) }
       have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q13 5 q3 15 rfl rfl) _ _ (Tropic.spot_intro q9 q13 3 q5 15 rfl rfl) _ _ (Tropic.spot_intro q9 q13 4 q6 15 rfl rfl) (@Eq.refl (Hy ℝ) q6)
       have q15 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q14)
       let q19 := Scale.v receipt
       let q22 := Slack 600000000
       have q24 := fun (q21 : Tropic.Good q9 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q22) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q9 q22 true q21)
       have q25 := Tropic.Step.cmp_link q9 q19 q22 q12 (@tall _ instBigReceipt) q24
       have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q13 1 q12 15 rfl rfl)
       have q30 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q29)
       have q34 := Tropic.spot_intro q9 q13 7 (Scale.R.val y) 15 rfl rfl
       have q35 := Tropic.Lin.ofZero _ _ false (Scale.R.val y) _ (@Tropic.Lin.rzNeg q9 q13 _ (@Tropic.Lin.radd q9 q13 q4 _ (Tropic.spot_intro q9 q13 0 q4 15 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 8 _ 15 rfl rfl) _ _ q34
         (@Tropic.Op.subRow q9 _ _)))
       have q36 := Tropic.spot_intro q9 q13 8 (Scale.R.val u) 15 rfl rfl
       have q65 := Tropic.spot_intro q9 q13 2 (Scale.R.val s) 15 rfl rfl
       have q73 := @Iff.mp _ (¬Tropic.Cmp q9 q19 q12 q4) (@Iff.refl _) ey
       have q74 := Tropic.checked q9 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
       have q76 := fun (q1 : ¬Scale.Tiny receipt q6) => have q20 := (fun (q18 : ¬Tropic.Cmp q9 q19 q12 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q25 :);
         have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q13 1 q12 15 rfl rfl) _ _ (Tropic.spot_intro q9 q13 4 q6 15 rfl rfl) (Classical.byContradiction q20) q25 (Tropic.Mag.rootMark q9 q19) :); have q55 := (fun
         (q16 : Tropic.Cmp q9 q11 q6 q3) => have q28 := (fun (q17 : Tropic.Good q9 false false q2) => have q27 := (Tropic.Step.prod_left q9 q2 (Scale.R.val y) q3 rfl q17 :); (Tropic.Step.cmp_link _ _ _ _ q16 q26 q27 :) :);
         have q32 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q13 q19 _ (@Tropic.Mag.ofMul q9 q13 q2 _ (Tropic.spot_intro q9 q13 6 q2 15 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 7 _ 15 rfl rfl) q3 _
         (Tropic.spot_intro q9 q13 5 q3 15 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q11 q6 q3 q16 q26))) _ q31 :); have q40 := (fun (q38 : Tropic.Good q9 false false (Scale.R.val y)) => have q39 := (Tropic.Step.prod_right q9 q2
         (Scale.R.val y) q3 rfl q38 :); (Tropic.Step.cmp_link _ _ _ _ q16 q26 q39 :) :); have q45 := (fun (q37 : Tropic.Cmp q9 q11 (Scale.R.val y) (Scale.R.val u)) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _
         (Tropic.spot_intro q9 q13 1 q12 15 rfl rfl) (@Scale.R.mod receipt u) (Tropic.Step.cmp_link _ _ _ _ q37 q40) (Tropic.Mag.rootMark q9 q19) :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q9 q13 q19 _
         (@Tropic.Mag.weak q9 q13 q19 q11 q6 _ (Tropic.spot_intro q9 q13 4 q6 15 rfl rfl) q3 _ (Tropic.spot_intro q9 q13 5 q3 15 rfl rfl) q16 q26 (@Tropic.Mag.twoMark q9 q19)) _ (@Tropic.Mag.weak q9 q13 q19 q11 _ _ q34 _ _ q36 q37 q40
         (@Tropic.Mag.twoMark q9 q19))) :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q32) _ q42 :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q13 6 q2 15 rfl rfl) _ _
         (Tropic.spot_intro q9 q13 1 q12 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) ex) q28 _ q43 (@Tropic.checked q9 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q49 := (fun (q33 : ¬Tropic.Cmp q9 q11 (Scale.R.val y) q4) =>
         have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q13 0 q4 15 rfl rfl) q33 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q36 q45)
         (Tropic.Pack.spot (Nat.pow 15 0)) q46 :); (Tropic.Lin.finish q9 q13 false (Scale.R.val y) false (Tropic.Pack.spot (Nat.pow 15 7)) q34 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 0))))
         (Tropic.Lin.plus _ _ _ _ _ q35 _ q47) 0 (@Tropic.checked q9 q13 _ 15 rfl rfl) q40 :) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q40 :); have q51 := (Tropic.Mag.strong _ _ q19 _ _ _
         (Tropic.spot_intro q9 q13 0 q4 15 rfl rfl) _ _ (Tropic.spot_intro q9 q13 1 q12 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) ey) q50 :); have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.plus q9 q13 q19 _
         (@Tropic.Mag.weak q9 q13 q19 q11 q6 _ (Tropic.spot_intro q9 q13 4 q6 15 rfl rfl) q3 _ (Tropic.spot_intro q9 q13 5 q3 15 rfl rfl) q16 q26 (@Tropic.Mag.twoMark q9 q19)) _ (@Tropic.Mag.weak q9 q13 q19 q11 _ _ q34 q4 _
         (Tropic.spot_intro q9 q13 0 q4 15 rfl rfl) (Classical.byContradiction q49) q40 (@Tropic.Mag.twoMark q9 q19))) :); have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q32) _ q52 :);
         have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q13 6 q2 15 rfl rfl) _ _ (Tropic.spot_intro q9 q13 1 q12 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) ex) q28 _ q53 (@Tropic.checked q9 q13 _ 15 rfl rfl) :);
         (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q13 5 q3 15 rfl rfl) q55 :); have q60 := (fun (q10 : ¬Tropic.Cmp q9 q11 q6 q5) =>
         have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q13 3 q5 15 rfl rfl) q10 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q56 (Tropic.Pack.spot (Nat.pow 15 3)) q57 :);
         (Tropic.Lin.finish q9 q13 false q6 false (Tropic.Pack.spot (Nat.pow 15 4)) (@Tropic.spot_intro q9 _ 4 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
         (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q58) 0
         (@Tropic.checked q9 q13 _ 15 rfl rfl) q26 :) :); have q63 := (fun (q7 : Tropic.Good q9 false false q4) => have q61 := (Tropic.Step.prod_right q9 (Scale.R.val s) q4 q5 rfl q7 :); (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q60) q26 q61 :) :); have q64 := (Tropic.Mag.plus _ _ _ _ q30 _ (@Tropic.Mag.ofUnit q9 q13 q19 _ (@Tropic.Mag.ofMul q9 q13 _ _ (@Tropic.spot_intro q9 q13 2 _ 15 rfl rfl) q4 _
         (Tropic.spot_intro q9 q13 0 q4 15 rfl rfl) q5 _ (Tropic.spot_intro q9 q13 3 q5 15 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q11 q6 q5 (Classical.byContradiction q60) q26))) :); have q69 := (fun (q66 : Tropic.Good q9 false false
         (Scale.R.val s)) => have q67 := (Tropic.Step.prod_left q9 (Scale.R.val s) q4 q5 rfl q66 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q26 q67 :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ q65 _ _
         (Tropic.spot_intro q9 q13 1 q12 15 rfl rfl) (@Scale.R.mod receipt s) q69 (Tropic.Mag.rootMark q9 q19) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q13 4 q6 15 rfl rfl) _ _
         (Tropic.spot_intro q9 q13 3 q5 15 rfl rfl) (Classical.byContradiction q60) q26 (Tropic.Mag.twoMark q9 q19) :); have q72 := (Tropic.Mag.plus _ _ _ _ q31 _ (Tropic.Mag.plus _ _ _ _ q70 _ q71) :);
         have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q13 0 q4 15 rfl rfl) _ _ (Tropic.spot_intro q9 q13 1 q12 15 rfl rfl) q73 q63 _ (Tropic.Mag.plus _ _ _ _ q64 _ q72) q74 :); (Tropic.Mag.finish _ _ q75 :)
       exact Classical.byContradiction q76)
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := fun (q1 : ¬AlmostEq (Scale.v receipt) (Scale.R.val (x * y)) (Scale.R.val (s * u))) => q1 (@Iff.mpr _ _ (@Iff.refl _) (@Iff.mp _ _ (@Iff.refl _) this))
     exact Classical.byContradiction q3)
  exact stable _ _ _ _ (priceTag_eq b a i) (t i)

/-- Match of rectangle masses through receipt transfers lane-averaged statistics. -/
theorem cross_report {X : Sheet p V} {Y : Sheet p W}
    (hx : ∀ v l, (X v l).On (grid G)) (hy : ∀ v l, (Y v l).On (grid receipt))
    (lx : Legal X) (ly : Legal Y)
    (h : ∀ v l w m a b, (both (X v l) (X w m) a b).val =ₐ[receipt.v]
      (both (Y v l) (Y w m) a b).val) (b a g v w) :
    (report X b a g v w / V.dim).val =ₐ[receipt.v]
      (report Y b a g v w / W.dim).val := by
  unfold report
  rw [div_eq_inv_mul,div_eq_inv_mul, ← ravg_mul _ (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_hear J) (legal_auto V J)) (legal_auto b J)) (legal_auto (sound G a) J)) (Plot.app
                                                        (Plot.app (lx J) (legal_auto v J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
                                                        (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                        ρ.1.2 ≃ ρ.2) (HEquiv (Lane p.I lanes) (Lane p.I lanes)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                        Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane p.I lanes)) (Lane p.I lanes)) (relay g)) J) a_1)))) (Plot.app (Plot.app (lx J) (legal_auto w J)) a_1)), ← ravg_mul _
    (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_hear J) (legal_auto W J)) (legal_auto b J)) (legal_auto (sound receipt a) J)) (Plot.app (Plot.app (ly J) (legal_auto v J))
          (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))
          (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Lane p.I lanes) (Lane p.I lanes)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane p.I lanes)) (Lane p.I lanes)) (relay g)) J) a_1)))) (Plot.app (Plot.app (ly J) (legal_auto w J)) a_1))]
  apply cross _ (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (dim V)⁻¹ J)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_hear J) (legal_auto V J)) (legal_auto b J)) (legal_auto
    (sound G a) J)) (Plot.app (Plot.app (lx J) (legal_auto v J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Lane p.I lanes) (Lane p.I lanes)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane p.I lanes)) (Lane p.I lanes)) (relay g)) J) a_1)))) (Plot.app (Plot.app
    (lx J) (legal_auto w J)) a_1)))
  intro
  rw [← div_eq_inv_mul, ← div_eq_inv_mul]
  exact cross_hear (hx ..) (hx ..) (hy ..) (hy ..) (h _ _ _ _) b a
