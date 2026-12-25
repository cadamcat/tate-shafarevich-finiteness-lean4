-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Late
public import OAI.NumberTheory.EllipticRank.XTR.Play.Line
public import OAI.NumberTheory.EllipticRank.XTR.Play.Span

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
open Gain

namespace Deck

/-- Prefix tester for step i, with exchangeability from i onward. -/
structure Predict (d : Deck (room Ω pos)) (i : Bank) (Z : (room Ω pos).Ray) : Prop where
  cal : d.bay.Cal Z
  moves (k) (ge : hval i ≤ hval k) :
    ∃ a, Z.pull a ≈ᵣ[peak G] Z ∧ d.Spot a (ipair live i) (ipair live k)

variable {d : Deck (room Ω pos)}

/-- Program prefix before step i satisfies Predict even after
a tame bend, by active exchangeability. -/
theorem Plays.predict (p : d.Plays) (m : d.Free) (i q s)
    {c : Curve G} (t : c.Tame (peak G)) :
    d.Predict i ((d.path live q s (hval i)).bend c) := by
  have w := d.path_wave live q s (hval i)
  refine ⟨w.beam.fst.bendZ t w.fst,?_⟩
  intro k ge
  obtain ⟨a,h⟩ := m (switch k i)
  refine ⟨a,?_, by simpa using h k⟩
  rw [Ray.bend_pull]
  apply Ray.Near.bendZ t (w.fst.pull _) w.fst
  apply p.hold _ _ _ (by (suffices qqq0 : ∀ (capture : ℕ) (i : Fin capture), i.val ≤ capture from (by
                             set_option backward.isDefEq.respectTransparency false in
                             have qq20 := fun (qq1 : ShelfModel.Stage) => have qq18 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (QN 506000000) qq2) => have qq16 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Fin (qq2
                               (qq4.run i))) (qq6 : Rep qq4.stage i qq5) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => qq2 (qq4.run i)) (@Transfer.Prog.models_empty qq4.stage) (Rep.reidx qq3 qq4) :);
                               have qq8 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin N) _ i _ qq5 qq7 qq6 :); have qq9 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N i) _ qq8 :); have qq10 := (Transfer.Prog.models_push _
                               (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq5 i).val) (@Transfer.Prog.models_empty qq4.stage) qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => qq2 (qq4.run i)) qq10
                               (Rep.reidx qq3 qq4) :); have qq12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq11 :); have qq14 := (fun (qq13 : ShelfModel.Sample) => qqq0 (qq2 (qq4.run qq13)) (qq5 qq13) :);
                               (Transfer.doneBase qq4.stage _ (Transfer.finish _ _ qq12 qq14) :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2
                               (@Transfer.Prog.models_empty qq1) qq3)) qq16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq18 :)
                             exact Transfer.doneClose _ _ qq20); clear i w ge h; intro capture i); omega)
  intro j lt
  have jki : j ≠ k ∧ j ≠ i := by (suffices qqq0 : ∀ (capture : ℕ) (j i : Fin capture), j.val < i.val → ∀ (k : Fin capture), i.val ≤ k.val → ¬j = k ∧ ¬j = i from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have qq51 := fun (qq1 : ShelfModel.Stage) => have qq49 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (QN 506000000) qq2) => have qq47 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Fin
                                       (qq2 (qq4.run i))) (qq6 : Rep qq4.stage j qq5) => have qq45 := (fun (qq7 : Reidx qq4.stage) (qq8 : (i : ShelfModel.Sample) → Fin (qq2 (qq4.run (qq7.run i)))) (qq9 : Rep qq7.stage i qq8) =>
                                       have qq10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => qq2 (qq4.run (qq7.run i))) (@Transfer.Prog.models_empty qq7.stage) (Rep.reidx (Rep.reidx qq3 qq4) qq7) :);
                                       have qq11 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin N) _ j _ (fun i => qq5 (qq7.run i)) qq10 (Rep.reidx qq6 qq7) :); have qq12 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@hval._proof_1 N j) _ qq11 :); have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (qq5 (qq7.run i)).val) (@Transfer.Prog.models_empty qq7.stage) qq12 :);
                                       have qq14 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin N) _ i _ qq8 qq10 qq9 :); have qq15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N i) _ qq14 :);
                                       have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq8 i).val) qq13 qq15 :); have qq17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ qq16 :);
                                       have qq44 := (fun (qq18 : Reidx qq7.stage) (qq19 : ∀ (i : ShelfModel.Sample), (qq5 (qq7.run (qq18.run i))).val < (qq8 (qq18.run i)).val) => have qq23 := (Rep.reidx (Rep.reidx
                                       (Rep.reidx qq3 qq4) qq7) qq18 :); have qq42 := (fun (qq20 : Reidx qq18.stage) (qq21 : (i : ShelfModel.Sample) → Fin (qq2 (qq4.run (qq7.run (qq18.run (qq20.run i)))))) (qq22 : Rep qq20.stage k qq21) =>
                                       have qq24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => qq2 (qq4.run (qq7.run (qq18.run (qq20.run i))))) (@Transfer.Prog.models_empty qq20.stage) (Rep.reidx qq23 qq20) :);
                                       have qq25 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin N) _ i _ (fun i => qq8 (qq18.run (qq20.run i))) qq24 (Rep.reidx (Rep.reidx qq9 qq18) qq20) :);
                                       have qq26 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 N i) _ qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (qq8 (qq18.run (qq20.run i))).val)
                                       (@Transfer.Prog.models_empty qq20.stage) qq26 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin N) _ k _ qq21 qq24 qq22 :); have qq29 := (Transfer.Prog.rep_read _ _ _ _ _
                                       (@hval._proof_1 N k) _ qq28 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval k) _ (fun i => (qq21 i).val) qq27 qq29 :); have qq31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                       ρ.1.2 ≤ ρ.2) _ _ qq30 :); have qq41 := (fun (qq32 : Reidx qq20.stage) (qq33 : ∀ (i : ShelfModel.Sample), (qq8 (qq18.run (qq20.run (qq32.run i)))).val ≤ (qq21 (qq32.run i)).val) =>
                                       have qq34 := (Transfer.tr_eq _ _ _ _ _ _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (Rep.reidx qq6 qq7) qq18) qq20) qq32) (@Rep.reidx _ _ _ k qq21 qq22 qq32) :);
                                       have qq35 := (Transfer.tr_eq _ _ _ _ _ _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (Rep.reidx qq6 qq7) qq18) qq20) qq32) (@Rep.reidx _ _ _ i _ (Rep.reidx
                                       (Rep.reidx qq9 qq18) qq20) qq32) :); have qq36 := (Transfer.tr_and _ _ _ _ (Transfer.tr_not _ _ qq34) (Transfer.tr_not _ _ qq35) :); have qq39 := (fun (qq37 : ShelfModel.Sample) => qqq0 _ _ _ (qq19
                                       (qq20.run (qq32.run qq37))) _ (qq33 qq37) :); (Transfer.doneBase qq32.stage _ (Transfer.finish _ _ qq36 qq39) :) :); (Transfer.dischargeProof _ _ _ ge _ qq31 qq41 :) :); (Transfer.discharge _ _
                                       (HFin N) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx
                                       (Rep.reidx qq3 qq4) qq7) qq18))) qq42 :) :); (Transfer.dischargeProof _ _ _ lt _ qq17 qq44 :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                       (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ _ qq2 qq3 qq4))) qq45 :) :); (Transfer.discharge _ _ (HFin N) _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _
                                       (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq49 :)
                                     exact Transfer.doneClose _ _ qq51); clear i w k ge h j lt; intro capture j i lt k ge); omega
  simpa [switch_other jki.1 jki.2] using h j

theorem Plays.model (p : d.Plays) (m : d.Free) (g v s i)
    {c : Curve G} (t : c.Tame (peak G)) :
    d.Predict i ((d.line g v s (hval i)).bend c) := by
  let r := (g*cool).curve G
  let b : Curve G :=
    ⟨fun x => c (r x),c.mono.comp r.mono,fun _ h => c.mod (r.mod h),by exact fun I => plot_fun fun J r_1 x a => Plot.app (Plot.app (Curve.legal_run J) (legal_auto c J)) (Plot.app (Plot.app (Curve.legal_run J) (legal_auto r J)) ‹Plot x›)⟩
  have bt : b.Tame (peak G) := fun _ h => t ((g*cool).tame h)
  set R := d.path live (linear v) s (hval i)
  have : ((g*cool).on R).bend c = R.bend b := by
    (suffices q0 : ∀ (w : NSA.Obj.El Ω), @Eq (Obj.Flag V) (Obj.Flag.rescore (Obj.Flag.rescore (R.val w) (curve (g * cool) G).run (curve (g * cool) G).mono (curve (g * cool) G).mod (curve (g * cool) G).legal) c.run c.mono c.mod c.legal)
       (Obj.Flag.rescore (R.val w) b.run b.mono b.mod b.legal) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        have q1 := @id (∀ (w : NSA.Obj.El (room Ω pos).Ω), (Ray.bend (on (g * cool) R) c).val w = (Ray.bend R b).val w) q0
        exact Ray.pilot_eq _ _ q1)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → c.run ((curve (g * cool) G).run x) = b.run x from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 qi2 qi3 qi4
                                                  have q1 := @Obj.Stage.Eval.x G κ C ((room Ω pos).V w) (R.val w) (R.val w) (Obj.stageOf (R.val w) (R.val w))
                                                  have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G b) (@Curve.mod G b) (@Curve.legal G b)
                                                  have q3 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve (g * cool) G)) (@Curve.mod G (curve (g * cool) G)) (@Curve.legal G (curve (g * cool) G))
                                                  have q4 := Obj.Stage.Eval.rescore q3 _ (@Curve.mono G c) (@Curve.mod G c) (@Curve.legal G c)
                                                  exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q4 q2)) q0)); intros; rfl
  rw [Deck.line,this]
  exact p.predict m _ _ _ bt

variable {f : Fuel} {i : Bank} {Z : (room Ω pos).Ray}

theorem Late.X_j {d : Deck E} (l : d.Late f) (u s) :
    (d.X u s).Mild (jGoal G) := by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    let q5 := Q 503500000
                                    let q6 := Tropic.Step.one q4
                                    have q7 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 510000000 rfl
                                    let q8 := Q 505000000
                                    have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
                                    have q10 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                                    let q11 := Scale.R.val (Scale.res G δ)
                                    let q12 := Tropic.Step.cost q4 q11
                                    let q13 := Scale.R.val (Scale.res G q8)
                                    let q14 := q8 - q13
                                    let q15 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => δ - q11) (Tropic.fork q4 1 (fun h => q6) fun h => q12)) (Tropic.fork q4 3 (fun h => q11)
                                                                       (Tropic.fork q4 4 (fun h => q8) fun h => Tropic.Step.cost q4 q13))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q13) (Tropic.fork q4 7 (fun h => Scale.R.val
                                      (Ray.energy (X d u s))) fun h => q5)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Step.cost q4 q5) fun h => q14) (Tropic.fork q4 11 (fun h => Q 510000000) fun h => Tropic.Step.cost q4 q8))) }
                                    have q16 := Tropic.spot_intro q4 q15 5 (Tropic.Step.cost q4 q13) 9 rfl rfl
                                    have q17 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q13) (Scale.v G))
                                    have q18 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                                    have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q6 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q16 q18)
                                    have q24 := Tropic.spot_intro q4 q15 11 (Q 510000000) 9 rfl rfl
                                    have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) _ _ q24 q9 q10 _ (@Tropic.Mag.weak q4 q15 _ _ _ _ q24 q6 _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) (@tall _ qi1)
                                      (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q4 _ q8 _ (@Tropic.Mag.rootMark q4 _))) (@Tropic.checked q4 q15 _ 9 rfl rfl)
                                    have q26 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 505000000 rfl
                                    have q27 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q8 q6) (@Iff.refl _) (Q_gap q26)
                                    let q28 := Tropic.Step.two q4
                                    have q29 := Tropic.spot_intro q4 q15 12 (Tropic.Step.cost q4 q8) 9 rfl rfl
                                    have q30 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q8 (Scale.v G))
                                    have q31 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q4 q15 4 q8 9 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q4 q8) (Tropic.Step.cmp_z _ _ _ _ q27) q30
                                    have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q15 _ q8 _ (@Tropic.spot_intro q4 q15 12 _ 9 rfl rfl) (@Tropic.Mag.leftMark q4 _ q8 _ (@Tropic.Mag.rootMark q4 _))) _ q31
                                    have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q15 _ _ (@Tropic.Mag.ofOne q4 q15 _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl))) _ q32
                                    have q36 := fun (q23 : ¬Tropic.Cmp q4 (Scale.v G) q8 q6) => have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) _ _
                                      (Tropic.spot_intro q4 q15 4 q8 9 rfl rfl) q23 q10 _ q33 (@Tropic.checked q4 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q25 q34) :)
                                    have q37 := Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q36)
                                    have q38 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q14) (@Iff.refl _) q37
                                    have q40 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q8 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                                    have q43 := fun (q22 : Tropic.Promo q4 true q8 q14) => have q39 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q22) (Tropic.Step.cmp_z _ _ _ _ q27) :);
                                      have q41 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q4 q15 4 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q15 10 q14 9 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q22) (Tropic.Step.cmp_z _ _ _ _ q27)
                                      (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 10 q14 9 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) q38 q39 _
                                      (Tropic.Mag.plus _ _ _ _ q40 _ q41) (@Tropic.checked q4 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :)
                                    have q44 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 10 q14 9 rfl rfl) q43
                                    have q48 := fun (q20 : ¬Tropic.Promo q4 true q8 q13) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 6 q13 9 rfl rfl) q20 :); have q45 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q8 _
                                      (@Tropic.Lin.radd q4 q15 q14 _ (@Tropic.spot_intro q4 q15 10 q14 9 rfl rfl) q13 _ (Tropic.spot_intro q4 q15 6 q13 9 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 4 q8 9 rfl rfl)
                                      (@Tropic.Op.subRow q4 q8 q13))) _ q45 :); (Tropic.Lin.finish q4 q15 true q8 true (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.spot_intro q4 q15 4 q8 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 10)) (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 10))))) q46 0 (@Tropic.checked q4 q15 _ 9 rfl rfl)
                                                                                   (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q8) (@And.left _ _ (@Q_large _))) :)
                                    have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                                    have q50 := Tropic.Step.cmp_link _ q28 _ _ q49 (Tropic.Step.cmp_z _ _ _ _ q27)
                                    have q51 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q13) (Scale.v G))
                                    have q52 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q4 q15 6 q13 9 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q4 q13) q50 q51
                                    have q53 := Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.weak q4 q15 _ q28 q8 _ (Tropic.spot_intro q4 q15 4 q8 9 rfl rfl) q13 _ (Tropic.spot_intro q4 q15 6 q13 9 rfl rfl) q49
                                      (Tropic.Step.cmp_z _ _ _ _ q27) q51)
                                    have q54 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                    have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q8 9 rfl rfl) q27 q10 _ (Tropic.Mag.plus _ _ _ _ q19 _ q53) q54
                                    have q56 := Tropic.spot_intro q4 q15 7 (Scale.R.val (Ray.energy (X d u s))) 9 rfl rfl
                                    have q62 := fun (q60 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                      (Tropic.Step.of_zero q4 q5 true q60)
                                    have q63 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q4 q15 8 q5 9 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 9 _ 9 rfl rfl) (Tropic.Step.cost_lb q4 q5) q62 q51
                                    have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q15 _ q5 _ (@Tropic.spot_intro q4 q15 9 _ 9 rfl rfl) (@Tropic.Mag.leftMark q4 _ q5 q13 (Tropic.Mag.leftMark _ _ _ _ q17))) _ q63
                                    have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q15 _ _ (@Tropic.Mag.ofOne q4 q15 _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl))) _ q64
                                    have q72 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 0 _ 9 rfl rfl) q11 _ (Tropic.spot_intro q4 q15 3 q11 9 rfl rfl) q5 _
                                      (Tropic.spot_intro q4 q15 8 q5 9 rfl rfl) (@Tropic.Op.subRow q4 q5 q11)))
                                    have q75 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl)
                                    have q76 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q75)
                                    have q79 := fun (q77 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q77)
                                    have q82 := @Iff.mp _ (Tropic.Cmp q4 q11 (Scale.R.val (Ray.energy (X d u s))) q6) (@RTrop.grow G (dGoal G) (Ray.energy (X d u s)) 1) (@mild _ qi1 _ _ _ _ _ l u s)
                                    have q86 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q13 q5)
                                    have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q15 _ _ q75) _ (@Tropic.Mag.marked q4 q15 _ q13 _ q16 (@Tropic.Mag.leftMark q4 _ q13 q5 (@Tropic.Mag.rootMark q4 _)))
                                    have q94 := Tropic.Mag.plus _ _ _ _ q93 _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.weak q4 q15 _ q28 q13 _ (Tropic.spot_intro q4 q15 6 q13 9 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q4 q13) q50 q86) _
                                      (@Tropic.Mag.weak q4 q15 _ q28 q8 _ (Tropic.spot_intro q4 q15 4 q8 9 rfl rfl) q13 _ (Tropic.spot_intro q4 q15 6 q13 9 rfl rfl) q49 (Tropic.Step.cmp_z _ _ _ _ q27) q86))
                                    have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q15 4 q8 9 rfl rfl) q27 q10 _ q94 q54
                                    have q106 := fun (q1 : ¬Ray.Mild (jGoal G) (X d u s)) => have q58 := (fun (q57 : Tropic.Cmp q4 q13 (Scale.R.val (Ray.energy (X d u s))) q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q57) :);
                                      have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) _ _ q56 q58 q10 _ (@Tropic.Mag.weak q4 q15 _ _ _ _ q56 q6 _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl)
                                      (@Scale.R.mod G _) (@Tropic.Step.cmp_z q4 q13 _ q6 q58) (@Tropic.Mag.rightMark q4 _ _ _ q17)) (@Tropic.checked q4 q15 _ 9 rfl rfl) :); have q68 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) q5 q6) =>
                                      have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q15 8 q5 9 rfl rfl) q2 q10 _ q65 (@Tropic.checked q4 q15 _ 9 rfl rfl) :);
                                      have q67 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q59) q66 :); (Tropic.Mag.finish _ _ q67 :) :); have q69 := (Tropic.Op.impApp _ _ (@Scale.res_approx G δ)
                                      (Classical.byContradiction q68) :); have q70 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 (δ - q11)) (@Iff.refl _) q69 :); have q85 := (fun (q74 : Tropic.Cmp q4 q28 q12 q6) =>
                                      have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q12 9 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) q74 q79 (Tropic.Mag.twoMark q4 q13) :);
                                      have q81 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q12 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q76 _ q80) (@Tropic.checked q4 q15 _ 9 rfl rfl) :);
                                      have q83 := (Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) q82 (Tropic.Step.cmp_z _ _ _ _ q58) q81 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) _ _ q56 q58 q10 _ q83 (@Tropic.checked q4 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q87 := (Tropic.Mag.weak _ _ _ q28 _ _
                                      (Tropic.spot_intro q4 q15 2 q12 9 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 q11 9 rfl rfl) (Tropic.Step.cost_ub _ _ q85) q79 q86 :); have q88 := (Tropic.Mag.plus _ _ _ _ q87 _
                                      (@Tropic.Mag.marked q4 q15 _ q5 _ (@Tropic.spot_intro q4 q15 9 _ 9 rfl rfl) (@Tropic.Mag.rightMark q4 _ q13 q5 (@Tropic.Mag.rootMark q4 _))) :); have q97 := (fun (q73 : Tropic.Cmp q4 q28 q11 q5) =>
                                      have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.weak q4 q15 _ q28 q5 _ (Tropic.spot_intro q4 q15 8 q5 9 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 9 _ 9 rfl rfl)
                                      (Tropic.Step.cost_lb q4 q5) q62 q86) _ (@Tropic.Mag.weak q4 q15 _ q28 q11 _ (Tropic.spot_intro q4 q15 3 q11 9 rfl rfl) q5 _ (Tropic.spot_intro q4 q15 8 q5 9 rfl rfl) q73
                                      (@Tropic.Step.cmp_link q4 q28 q12 q11 (Tropic.Step.cost_ub _ _ q85) q79) q86)) :); have q90 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q12 9 rfl rfl) _ q89
                                      (@Tropic.checked q4 q15 _ 9 rfl rfl) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) q82 (Tropic.Step.cmp_z _ _ _ _ q58) q90 :);
                                      have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q6 9 rfl rfl) _ _ q56 q58 q10 _ q91 (@Tropic.checked q4 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _
                                      (Tropic.Mag.joinOut _ _ _ _ q92 q95) :) :); have q98 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q15 8 q5 9 rfl rfl) q97 :); have q101 := (Tropic.Step.cmp_link _ q28 _ _
                                      (Tropic.Step.cost_ub _ _ q85) q79 :); have q103 := (fun (q71 : ¬Tropic.Cmp q4 q28 q11 (δ - q11)) => have q99 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q15 0
                                      (δ - q11) 9 rfl rfl) q71 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) q98 (Tropic.Pack.spot (Nat.pow 9 0)) q99 :);
                                      (Tropic.Lin.finish q4 q15 false q11 true (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q4 q15 3 q11 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8)))
                                      (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q100) 0 (@Tropic.checked q4 q15 _ 9 rfl rfl) q101 :) :); have q104 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q103) q101 :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q70 q104 _
                                      (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.ofUnit q4 q15 _ _ (Tropic.Mag.negUnit _ _ _ q75)) _ (@Tropic.Mag.scaleLB q4 q15 _ q11 _
                                      (Tropic.spot_intro q4 q15 2 q12 9 rfl rfl))) _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.weak q4 q15 _ q28 q12 _ (Tropic.spot_intro q4 q15 2 q12 9 rfl rfl) q11 _
                                      (Tropic.spot_intro q4 q15 3 q11 9 rfl rfl) (Tropic.Step.cost_ub _ _ q85) q79 (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.weak q4 q15 _ q28 q11 _ (Tropic.spot_intro q4 q15 3 q11 9 rfl rfl) _ _
                                      (Tropic.spot_intro q4 q15 0 (δ - q11) 9 rfl rfl) (Classical.byContradiction q103) q101 (Tropic.Mag.twoMark q4 (Scale.v G))))) (@Tropic.checked q4 q15 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q105 :)
                                    exact Classical.byContradiction q106)

set_option maxHeartbeats 4000000 in
theorem Late.W_j {d : Deck E} (l : d.Late f) (u s) :
    (d.Wind u s).Mild (jGoal G) := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Q 503500000
   let q6 := Tropic.Step.one q4
   have q7 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 510000000 rfl
   let q8 := Q 505000000
   have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
   have q10 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
   let q11 := Q 504000000
   let q12 := Scale.R.val (Scale.res G q8)
   have q13 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 q12) (Scale.v G)) q5)
   have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
   let q15 := Scale.R.val (Scale.res G δ)
   let q16 := δ - q15
   let q17 := Scale.R.val (Ray.energy (Wind d u s))
   let q18 := q8 - q12
   let q19 := Tropic.Step.cost q4 q8
   let q20 := Tropic.Step.cost q4 q15
   let q21 := 2 * clip
   let q22 := Scale.R.val (Scale.res G q21)
   have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q24 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (punch G ^ 2))
   let q25 := clip ^ 4
   let q26 := 2 * q25
   let q27 := Scale.R.val (Scale.res G q26)
   have q28 := @wind_energy._proof_1 _ qi1
   let q29 := q26 - q27
   let q30 := q21 - q22
   let q31 : (Tropic.Basis q4) := { base := 29, env := Tropic.fork q4 13 (Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q16) (Tropic.fork q4 1 (fun h => q6) fun h => q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q8)
                                      fun h => Tropic.Step.cost q4 q12) (Tropic.fork q4 5 (fun h => q12) fun h => q17))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 8 (fun h => q11) fun h =>
                                      Tropic.Step.cost q4 q11)) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q18) fun h => q19) (Tropic.fork q4 12 (fun h => Q 510000000) fun h => q15)))) (Tropic.fork q4 20 (Tropic.fork q4 16
     (Tropic.fork q4 14 (fun h => q20) (Tropic.fork q4 15 (fun h => q22) fun h => Scale.R.val (punch G) ^ 2)) (Tropic.fork q4 18 (Tropic.fork q4 17 (fun h => q24) fun h => Scale.R.val (Ray.energy (X d u s))) (Tropic.fork q4 19 (fun h =>
     Scale.R.val (2 * punch G ^ 2) * Scale.R.val (Ray.energy (X d u s))) fun h => q25))) (Tropic.fork q4 23 (Tropic.fork q4 21 (fun h => q27) (Tropic.fork q4 22 (fun h => Scale.R.val (Scale.res' G q26 q28) + Scale.R.val
     (2 * punch G ^ 2 * Ray.energy (X d u s))) fun h => Tropic.Op.sub q4 q17 (Scale.R.val (Scale.res' G q26 q28) + Scale.R.val (2 * punch G ^ 2 * Ray.energy (X d u s))))) (Tropic.fork q4 25 (Tropic.fork q4 24 (fun h => q26) fun h => q29)
     (Tropic.fork q4 26 (fun h => q21) fun h => q30)))) }
   have q32 := Tropic.spot_intro q4 q31 4 (Tropic.Step.cost q4 q12) 29 rfl rfl
   have q33 := Tropic.Mag.marked _ _ _ _ _ q32 (Tropic.Mag.rightMark _ _ _ _ q14)
   have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q6 29 rfl rfl))) _ q33
   have q39 := Tropic.spot_intro q4 q31 12 (Q 510000000) 29 rfl rfl
   have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ q39 q9 q10 _ (@Tropic.Mag.weak q4 q31 _ _ _ _ q39 q6 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
     (@Tropic.Mag.rightMark q4 _ q8 _ (@Tropic.Mag.rootMark q4 _))) (@Tropic.checked q4 q31 _ 29 rfl rfl)
   have q41 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 505000000 rfl
   have q42 := @Iff.mp _ (¬Tropic.Cmp q4 q11 q8 q6) (@Iff.refl _) (Q_gap q41)
   let q43 := Tropic.Step.two q4
   have q44 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q8 (Scale.v G))
   have q45 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 11 q19 29 rfl rfl) (Tropic.Step.cost_lb q4 q8) (Tropic.Step.cmp_z _ _ _ _ q42) q44
   have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q31 _ q8 _ (@Tropic.spot_intro q4 q31 11 q19 29 rfl rfl) (@Tropic.Mag.leftMark q4 _ q8 _ (@Tropic.Mag.rootMark q4 _))) _ q45
   have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q31 _ _ (@Tropic.Mag.ofOne q4 q31 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl))) _ q46
   have q50 := fun (q38 : ¬Tropic.Cmp q4 (Scale.v G) q8 q6) => have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q38 q10 _ q47
     (@Tropic.checked q4 q31 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q48) :)
   have q51 := Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q50)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q18) (@Iff.refl _) q51
   have q54 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl)
   have q55 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q54)
   have q56 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q4 q31 11 q19 29 rfl rfl)
   have q58 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q54)
   have q61 := fun (q59 : Tropic.Good q4 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q59)
   have q65 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 11 q19 29 rfl rfl) (Tropic.Step.cost_lb q4 q8) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q4 q11)
   have q66 := Tropic.Mag.ofUnit _ _ q11 _ q54
   have q69 := fun (q57 : Tropic.Cmp q4 q43 q19 q6) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 11 q19 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q57 q61 (Tropic.Mag.twoMark q4 q11) :);
     have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q31 11 q19 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q58 _ q62) (@Tropic.checked q4 q31 _ 29 rfl rfl) :); have q64 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q4 q31 11 q19 29 rfl rfl) q63 :); have q67 := (Tropic.Mag.plus _ _ _ _ q64 _ q65 :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q42 q10 _ (Tropic.Mag.plus _ _ _ _ q66 _ q67) (@Tropic.checked q4 q31 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q68 :)
   have q70 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 11 q19 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) (Tropic.Step.cost_ub _ _ q69) q61 (Tropic.Mag.twoMark q4 (Scale.v G))
   have q74 := fun (q37 : Tropic.Promo q4 true q8 q18) => have q53 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q37) (Tropic.Step.cmp_z _ _ _ _ q42) :); have q71 := (Tropic.Mag.weak _ _ _ q43 _ _
     (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 10 q18 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q37) (Tropic.Step.cmp_z _ _ _ _ q42) (Tropic.Mag.twoMark q4 (Scale.v G)) :);
     have q72 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q55 _ q56) _ (Tropic.Mag.plus _ _ _ _ q70 _ q71) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 10 q18 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q52 q53 _ q72 (@Tropic.checked q4 q31 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :)
   have q75 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q31 10 q18 29 rfl rfl) q74
   have q79 := fun (q35 : ¬Tropic.Promo q4 true q8 q12) => have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) q35 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 5))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q75 :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q31 _ q8 _ (@Tropic.Lin.radd q4 q31 q18 _
     (@Tropic.spot_intro q4 q31 10 q18 29 rfl rfl) q12 _ (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) q8 _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) (@Tropic.Op.subRow q4 q8 q12))) _ q76 :);
     (Tropic.Lin.finish q4 q31 true q8 true (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot
        (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))) q77 0
        (@Tropic.checked q4 q31 _ 29 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q8) (@And.left _ _ (@Q_large _))) :)
   have q80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79)
   have q81 := Tropic.Step.cmp_link _ q43 _ _ q80 (Tropic.Step.cmp_z _ _ _ _ q42)
   have q82 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 q12) (Scale.v G)) q5)
   have q83 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) _ _ q32 (Tropic.Step.cost_lb q4 q12) q81 q82
   have q84 := Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.weak q4 q31 _ q43 q8 _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q12 _ (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) q80 (Tropic.Step.cmp_z _ _ _ _ q42) q82)
   have q85 := Tropic.checked q4 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q42 q10 _ (Tropic.Mag.plus _ _ _ _ q34 _ q84) q85
   have q92 := fun (q90 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q90)
   have q93 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q31 7 _ 29 rfl rfl) (Tropic.Step.cost_lb q4 q5) q92 q82
   have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q31 _ q5 _ (@Tropic.spot_intro q4 q31 7 _ 29 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q5 q13)) _ q93
   have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q31 _ _ q54) _ q94
   have q98 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 504000000 rfl
   have q99 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q11 q6) (@Iff.refl _) (Q_gap q98)
   have q100 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q31 9 _ 29 rfl rfl) (Tropic.Step.cost_lb q4 q11) (Tropic.Step.cmp_z _ _ _ _ q99) q82
   have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 q31 _ q11 _ (@Tropic.spot_intro q4 q31 9 _ 29 rfl rfl) (@Tropic.Mag.leftMark q4 _ q11 q12 q14)) _ q100
   have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q31 _ _ q54) _ q101
   have q103 := Tropic.checked q4 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))) 29 rfl rfl
   have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) q99 q10 _ q102 q103
   have q112 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.radd q4 q31 q16 _ (Tropic.spot_intro q4 q31 0 q16 29 rfl rfl) q15 _ (Tropic.spot_intro q4 q31 13 q15 29 rfl rfl) q5 _
     (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) (@Tropic.Op.subRow q4 q5 q15)))
   have q114 := Tropic.spot_intro q4 q31 16 (Scale.R.val (punch G) ^ 2) 29 rfl rfl
   have q117 := Tropic.Op.scaleMul q4 2 (Scale.R.val (punch G) ^ 2) q24 1 2 rfl (Tropic.Op.castRow q4 2)
   have q118 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q31 17 q24 29 rfl rfl) _ _ q114 _ _ q117
   have q119 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzNeg _ _ _ q118)
   have q123 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzPlus q4 q31 _ (@Tropic.Lin.radd q4 q31 q27 _ (@Tropic.spot_intro q4 q31 21 q27 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q31 19 _ 29 rfl rfl) _ _
     (@Tropic.spot_intro q4 q31 22 _ 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q31 _ _ (@Tropic.spot_intro q4 q31 23 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q31 22 _ 29 rfl rfl) q17 _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl)
     (@Tropic.Op.subRow q4 q17 _)))
   have q126 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 q12) (Scale.v G))
   have q127 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q126)
   have q128 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q31 _ _ q54) _ (Tropic.Mag.marked _ _ _ _ _ q32 q127)
   have q129 := Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.plus q4 q31 _ _ (@Tropic.Mag.weak q4 q31 _ q43 q12 _ (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) _ _ q32 (Tropic.Step.cost_lb q4 q12) q81 (@Tropic.Mag.twoMark q4 _)) _
     (@Tropic.Mag.weak q4 q31 _ q43 q8 _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q12 _ (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) q80 (Tropic.Step.cmp_z _ _ _ _ q42) (@Tropic.Mag.twoMark q4 _)))
   have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q42 q10 _ q129 q85
   have q132 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 q12) (Scale.v G)) _ q54
   have q133 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 20 q25 29 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q99)
   have q134 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 q12) (Scale.v G)) _ q133
   have q136 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.rscale q4 q31 q26 _ (Tropic.spot_intro q4 q31 24 q26 29 rfl rfl) q25 _ (Tropic.spot_intro q4 q31 20 q25 29 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q4 _ q25 q26 1 2 rfl (Tropic.Op.castRow q4 2))))
   have q144 := fun (q142 : Tropic.Good q4 true true q25) => Tropic.Step.cmp_z _ _ _ _ q99 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q11 q25 3 rfl) (@Tropic.Step.sign_zero q4 q25 (@Tropic.Step.pow_even q4 q11 q25 2 rfl) q142))
   have q146 := fun (q139 : ¬Tropic.Promo q4 true q25 q26) => have q140 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q31 24 q26 29 rfl rfl) q139 :); have q141 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q31 _ q25 _
     (@Tropic.Lin.rscale q4 q31 q26 _ (Tropic.spot_intro q4 q31 24 q26 29 rfl rfl) q25 _ (Tropic.spot_intro q4 q31 20 q25 29 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ q25 q26 1 2 rfl (Tropic.Op.castRow q4 2)))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 24))) q140 :); (Tropic.Lin.finish q4 q31 true q25 true (Tropic.Pack.spot (Nat.pow 29 20)) (Tropic.spot_intro q4 q31 20 q25 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                     (Tropic.Pack.spot (Nat.pow 29 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 20)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24)))) q141 1
                                                     (@Tropic.checked q4 q31 _ 29 rfl rfl) q144 :)
   have q147 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q146)
   have q149 := fun (q135 : ¬Tropic.Cmp q4 q43 q26 q25) => have q137 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q31 20 q25 29 rfl rfl) q135 :); have q138 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 20))) q137 2 :); (Tropic.Lin.finish q4 q31 true q26 true (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.spot_intro q4 q31 24 q26 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 29 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 20)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))) 2))
                                     (Tropic.Lin.plus _ _ _ _ _ q136 _ q138) 0 (@Tropic.checked q4 q31 _ 29 rfl rfl) q147 :)
   have q150 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q146)
   have q153 := fun (q151 : Tropic.Good q4 false false q25) => Tropic.Step.cmp_z _ _ _ _ q99 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q11 q25 3 rfl) q151)
   have q154 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 q12) (Scale.v G))
   have q155 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 24 q26 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 20 q25 29 rfl rfl) (Classical.byContradiction q149) (Tropic.Step.cmp_link _ q43 _ _ q150 q153) q154
   have q156 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q31 _ _ (@Tropic.Mag.weak q4 q31 _ q43 q11 _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q31 9 _ 29 rfl rfl) (Tropic.Step.cost_lb q4 q11)
     (Tropic.Step.cmp_z _ _ _ _ q99) (@Tropic.Mag.twoMark q4 _)) 4) _ q155
   have q157 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q31 _ _ (@Tropic.Mag.marked q4 q31 _ q11 _ (@Tropic.spot_intro q4 q31 9 _ 29 rfl rfl) (@Tropic.Mag.leftMark q4 _ q11 q12 (Tropic.Mag.leftMark _ _ _ _ q126))) 4) _ q156
   have q158 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q134) _ q157
   have q165 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.rscale q4 q31 q26 _ (Tropic.spot_intro q4 q31 24 q26 29 rfl rfl) q25 _ (Tropic.spot_intro q4 q31 20 q25 29 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q4 _ q25 q26 1 2 rfl (Tropic.Op.castRow q4 2)))) _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.radd q4 q31 q29 _ (Tropic.spot_intro q4 q31 25 q29 29 rfl rfl) q27 _ (Tropic.spot_intro q4 q31 21 q27 29 rfl rfl) q26 _
     (Tropic.spot_intro q4 q31 24 q26 29 rfl rfl) (@Tropic.Op.subRow q4 q26 q27)))
   have q167 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q31 _ _ q54) _ (@Tropic.Mag.marked q4 q31 _ q12 _ q32 (@Tropic.Mag.rightMark q4 _ q11 q12 (@Tropic.Mag.rootMark q4 _)))
   have q168 := Tropic.Mag.plus _ _ _ _ q167 _ (@Tropic.Mag.plus q4 q31 _ _ (@Tropic.Mag.weak q4 q31 _ q43 q12 _ (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) _ _ q32 (Tropic.Step.cost_lb q4 q12) q81 (@Tropic.Mag.twoMark q4 _)) _
     (@Tropic.Mag.weak q4 q31 _ q43 q8 _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q12 _ (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) q80 (Tropic.Step.cmp_z _ _ _ _ q42) (@Tropic.Mag.twoMark q4 _)))
   have q169 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q42 q10 _ q168 q85
   have q170 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.marked q4 q31 _ q11 _ (@Tropic.spot_intro q4 q31 9 _ 29 rfl rfl) (@Tropic.Mag.leftMark q4 _ q11 q12 (@Tropic.Mag.rootMark q4 _))) 4
   have q171 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q31 _ _ q133) _ q170
   have q172 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q31 _ _ q54) _ q171
   have q173 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q11 q12)
   have q193 := Tropic.spot_intro q4 q31 23 (Tropic.Op.sub q4 q17 (Scale.R.val (Scale.res' G q26 q28) + Scale.R.val (2 * punch G ^ 2 * Ray.energy (X d u s)))) 29 rfl rfl
   have q194 := @Iff.mp (q17 ≤ Scale.R.val (Scale.res' G q26 q28 + 2 * punch G ^ 2 * Ray.energy (X d u s))) (Tropic.Good q4 true true (Tropic.Op.sub q4 q17 (Scale.R.val (Scale.res' G q26 q28) + Scale.R.val (2 * punch G ^ 2 * Ray.energy
     (X d u s))))) (@Tropic.Op.leSub q4 q17 _) (@Iff.mp _ _ (@RTrop.le G _ _) (@wind_energy G qi1 κ C E d u s))
   have q197 := @Iff.mp _ (Tropic.Good q4 true false q17) (@RTrop.le G 0 (Ray.energy (Wind d u s))) (@Ray.energy_nonneg G κ C E (Wind d u s))
   have q213 := Tropic.Mag.ofUnit _ _ q5 _ q54
   have q216 := Tropic.spot_intro q4 q31 18 (Scale.R.val (Ray.energy (X d u s))) 29 rfl rfl
   have q221 := Tropic.Mag.ofUnit _ _ q43 _ (Tropic.Mag.negUnit _ _ _ q54)
   have q224 := fun (q222 : Tropic.Good q4 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q222)
   have q233 := @Iff.mp _ (¬Tropic.Cmp q4 q43 q5 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q234 := Tropic.checked q4 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) 29 rfl rfl
   have q238 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q31 7 _ 29 rfl rfl) (Tropic.Mag.rootMark q4 q5)
   have q241 := @Iff.mp _ (Tropic.Cmp q4 q15 (Scale.R.val (Ray.energy (X d u s))) q6) (@RTrop.grow G (dGoal G) (Ray.energy (X d u s)) 1) (@mild _ qi1 _ _ _ _ _ l u s)
   have q247 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.rscale q4 q31 q21 _ (@Tropic.spot_intro q4 q31 26 q21 29 rfl rfl) q11 _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q4 _ q11 q21 1 2 rfl (Tropic.Op.castRow q4 2)))) _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.radd q4 q31 q30 _ (@Tropic.spot_intro q4 q31 27 q30 29 rfl rfl) q22 _ (Tropic.spot_intro q4 q31 15 q22 29 rfl rfl) q21 _
     (@Tropic.spot_intro q4 q31 26 q21 29 rfl rfl) (@Tropic.Op.subRow q4 q21 q22)))
   have q252 := Tropic.spot_intro q4 q31 9 (Tropic.Step.cost q4 q11) 29 rfl rfl
   have q253 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v G) q11) q12)
   have q254 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q253)
   have q255 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q31 _ _ q54) _ (Tropic.Mag.marked _ _ _ _ _ q252 q254)
   have q257 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q4 q31 _ (@Tropic.Lin.rscale q4 q31 q21 _ (Tropic.spot_intro q4 q31 26 q21 29 rfl rfl) q11 _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q4 _ q11 q21 1 2 rfl (Tropic.Op.castRow q4 2))))
   have q264 := fun (q260 : ¬Tropic.Promo q4 true q11 q21) => have q261 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q31 26 q21 29 rfl rfl) q260 :); have q262 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q31 _ q11 _
     (@Tropic.Lin.rscale q4 q31 q21 _ (Tropic.spot_intro q4 q31 26 q21 29 rfl rfl) q11 _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ q11 q21 1 2 rfl (Tropic.Op.castRow q4 2)))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 26))) q261 :); (Tropic.Lin.finish q4 q31 true q11 true (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 29 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 8)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 26)))) q262 1
                                                     (@Tropic.checked q4 q31 _ 29 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q11) (@And.left _ _ (@Q_large _))) :)
   have q265 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q264)
   have q267 := fun (q256 : ¬Tropic.Cmp q4 q43 q21 q11) => have q258 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) q256 :); have q259 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 8))) q258 2 :); (Tropic.Lin.finish q4 q31 true q21 true (Tropic.Pack.spot (Nat.pow 29 26)) (Tropic.spot_intro q4 q31 26 q21 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                    (Tropic.Pack.spot (Nat.pow 29 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 8)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) 2))
                                    (Tropic.Lin.plus _ _ _ _ _ q257 _ q259) 0 (@Tropic.checked q4 q31 _ 29 rfl rfl) q265 :)
   have q268 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q264)
   have q269 := Tropic.Step.cmp_link _ q43 _ _ q268 (Tropic.Step.cmp_z _ _ _ _ q99)
   have q270 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v G) q11) q12)
   have q271 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 26 q21 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) (Classical.byContradiction q267) q269 q270
   have q272 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q31 _ q43 q11 _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) _ _ q252 (Tropic.Step.cost_lb q4 q11) (Tropic.Step.cmp_z _ _ _ _ q99) (@Tropic.Mag.twoMark q4 _)) _ q271
   have q274 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q31 _ _ (@Tropic.Mag.ofUnit q4 q31 _ _ q54) _ (@Tropic.Mag.marked q4 q31 _ q12 _ q32 (@Tropic.Mag.rightMark q4 _ _ q12 q253))) _ (@Tropic.Mag.plus q4 q31 _ _
     (@Tropic.Mag.weak q4 q31 _ q43 q12 _ (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) _ _ q32 (Tropic.Step.cost_lb q4 q12) q81 q270) _ (@Tropic.Mag.weak q4 q31 _ q43 q8 _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q12 _
     (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) q80 (Tropic.Step.cmp_z _ _ _ _ q42) q270))
   have q275 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q42 q10 _ q274 q85
   have q294 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.marked q4 q31 _ q11 _ q252 (@Tropic.Mag.rightMark q4 _ q12 q11 (@Tropic.Mag.rootMark q4 _))) 4
   have q295 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q12 q11)
   have q296 := Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) _ _ q252 (Tropic.Step.cost_lb q4 q11) (Tropic.Step.cmp_z _ _ _ _ q99) q295
   have q301 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q31 _ _ q54) _ (@Tropic.Mag.marked q4 q31 _ q12 _ q32 (@Tropic.Mag.leftMark q4 _ q12 q11 (@Tropic.Mag.rootMark q4 _)))
   have q302 := Tropic.Mag.plus _ _ _ _ q301 _ (@Tropic.Mag.plus q4 q31 _ _ (@Tropic.Mag.weak q4 q31 _ q43 q12 _ (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) _ _ q32 (Tropic.Step.cost_lb q4 q12) q81 q295) _
     (@Tropic.Mag.weak q4 q31 _ q43 q8 _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q12 _ (Tropic.spot_intro q4 q31 5 q12 29 rfl rfl) q80 (Tropic.Step.cmp_z _ _ _ _ q42) q295))
   have q303 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 3 q8 29 rfl rfl) q42 q10 _ q302 q85
   have q326 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) q233 q10
   have q328 := Tropic.checked q4 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) 29 rfl rfl
   have q330 := fun (q1 : ¬Ray.Mild (jGoal G) (Wind d u s)) => have q88 := (fun (q87 : Tropic.Cmp q4 q12 q17 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q87) :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) q88 q10 _ (@Tropic.Mag.weak q4 q31 _ _ q17 _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) q6 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl)
     (@Scale.R.mod G _) (@Tropic.Step.cmp_z q4 q12 q17 q6 q88) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13))) (@Tropic.checked q4 q31 _ 29 rfl rfl) :); have q106 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) q5 q6) =>
     have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) q2 q10 _ q95 (@Tropic.checked q4 q31 _ 29 rfl rfl) :); have q97 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q86 q89) q96 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q97 q104) :) :); have q107 := (Tropic.Op.impApp _ _ (@Scale.res_approx G δ) (Classical.byContradiction q106) :); have q108 := (@Iff.mp _
     (¬Tropic.Cmp q4 (Scale.v G) q6 q16) (@Iff.refl _) q107 :); have q131 := (Tropic.Mag.joinOut _ _ _ _ q130 (@Tropic.Mag.forceOut q4 q31 _ q12 q6 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q17 _
     (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) q88 q10 _ (@Tropic.Mag.weak q4 q31 _ _ q17 _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) q6 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) (@Scale.R.mod G _)
     (@Tropic.Step.cmp_z q4 q12 q17 q6 q88) (@Tropic.Mag.rightMark q4 _ _ _ q126)) (@Tropic.checked q4 q31 _ 29 rfl rfl)) :); have q161 := (fun (q125 : ¬Tropic.Cmp q4 (Scale.v G) q26 q6) => have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 24 q26 29 rfl rfl) q125 q10 _ q158 (@Tropic.checked q4 q31 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q131 q159) :) :);
     have q162 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q26) (Classical.byContradiction q161) :); have q163 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q29) (@Iff.refl _) q162 :); have q190 := (fun
     (q124 : Tropic.Promo q4 true q17 q27) => have q174 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 21 q27 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q124)
     (Tropic.Step.cmp_z _ _ _ _ q88) q173 :); have q175 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q124) (Tropic.Step.cmp_z _ _ _ _ q88) :); have q180 := (fun (q166 : Tropic.Cmp q4 q43 q27 q25) =>
     have q176 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 21 q27 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 20 q25 29 rfl rfl) q166 q175 q173 :); have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q31 _ _
     (@Tropic.Mag.weak q4 q31 _ q43 q11 _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q31 9 _ 29 rfl rfl) (Tropic.Step.cost_lb q4 q11) (Tropic.Step.cmp_z _ _ _ _ q99) (@Tropic.Mag.twoMark q4 _)) 4) _
     (Tropic.Mag.plus _ _ _ _ q174 _ q176) :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) q88 q10 _ (Tropic.Mag.plus _ _ _ _ q172 _ q177)
     (@Tropic.checked q4 q31 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q169 q178) :) :); have q181 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q31 20 q25 29 rfl rfl) q180 :);
     have q182 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))) q181 2 :); have q187 := (fun (q164 : ¬Tropic.Promo q4 false q27 q29) => have q183 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q31 25 q29 29 rfl rfl) q164 :); have q184 := (Tropic.Lin.plus _ _ _ _ _ q182 (Tropic.Pack.spot (Nat.pow 29 25)) q183 :); have q185 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q165) _ q184 :);
     (Tropic.Lin.finish q4 q31 true q27 true (Tropic.Pack.spot (Nat.pow 29 21)) (Tropic.spot_intro q4 q31 21 q27 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 29 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 20)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 25)) (Tropic.Pack.spot (Nat.pow 29 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 20))) 2) (Tropic.Pack.spot (Nat.pow 29 25)))) q185 0 (@Tropic.checked q4 q31 _ 29 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q124) :) :); have q188 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q187) :); have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 25 q29 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q163 (Tropic.Step.cmp_link _ q43 _ _ q188 q175) _ (@Tropic.Mag.plus q4 q31 _ _ (@Tropic.Mag.strong q4 q31 _ q12 q6 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q17 _
     (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) q88 q10) _ (@Tropic.Mag.plus q4 q31 _ _ (@Tropic.Mag.weak q4 q31 _ q43 q17 _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) q27 _ (Tropic.spot_intro q4 q31 21 q27 29 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q124) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.weak q4 q31 _ q43 q27 _ (Tropic.spot_intro q4 q31 21 q27 29 rfl rfl) q29 _
     (Tropic.spot_intro q4 q31 25 q29 29 rfl rfl) q188 q175 (Tropic.Mag.twoMark q4 (Scale.v G))))) (@Tropic.checked q4 q31 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q189 :) :); have q191 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q31 21 q27 29 rfl rfl) q190 :); have q192 := (Tropic.Lin.plus _ _ _ _ _ q123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 21))) q191 :); have q199 := (fun (q196 : Tropic.Good q4 true true q17) =>
     Tropic.Step.cmp_z _ _ _ _ q88 (Tropic.Step.sign_zero _ _ q197 q196) :); have q201 := (fun (q122 : ¬Tropic.Promo q4 true q17 (Scale.R.val (2 * punch G ^ 2) * Scale.R.val (Ray.energy (X d u s)))) => have q195 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 19))) (@Tropic.Lin.ofNotPromo q4 q31 q17 _ _ _ (@Tropic.spot_intro q4 q31 19 _ 29 rfl rfl) q122) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23)))
     (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q193 q194) :); (Tropic.Lin.finish q4 q31 true q17 true (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 21)) (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 23))
     (Tropic.Pack.spot (Nat.pow 29 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 23))))) (Tropic.Lin.plus _ _ _ _ _ q192 _ q195) 0 (@Tropic.checked q4 q31 _ 29 rfl rfl) q199 :) :); have q204 := (fun (q121 : Tropic.Good q4 true true q24) => have q202 := (Tropic.Step.prod_sign q4 q24
     (Scale.R.val (Ray.energy (X d u s))) (Scale.R.val (2 * punch G ^ 2) * Scale.R.val (Ray.energy (X d u s))) rfl true false q121 (@Iff.mp _ _ (@RTrop.le G _ _) (@Ray.energy_nonneg G κ C E _)) :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q201) q202 :) :); have q206 := (fun (q116 : ¬Tropic.Cmp q4 q43 q24 (Scale.R.val (punch G) ^ 2)) => have q120 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q114 q116) 2 :); (Tropic.Lin.finish q4 q31 true q24 true (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.spot_intro q4 q31 17 q24 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 16)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) 2))
     (Tropic.Lin.plus _ _ _ _ _ q119 _ q120) 0 (@Tropic.checked q4 q31 _ 29 rfl rfl) q204 :) :); have q209 := (fun (q207 : Tropic.Good q4 false false q24) => Tropic.Step.cmp_link _ q43 _ _ (@Tropic.Step.promo_cmp q4 q17 _ _
     (Classical.byContradiction q201)) (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Step.prod_left q4 q24 _ _ rfl q207) :); have q211 := (fun (q115 : Tropic.Good q4 false false q22) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q206) q209 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 q22 _ 1 rfl) q115) :); have q212 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q31 15 q22 29 rfl rfl) _ _ q114 _ rfl q211 :);
     have q214 := (Tropic.Mag.ofUnit _ _ q5 _ q212 :); have q215 := (Tropic.Mag.ofUnit _ _ q5 _ (@Tropic.Mag.ofMul q4 q31 q24 _ (Tropic.spot_intro q4 q31 17 q24 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q31 18 _ 29 rfl rfl) _ _
     (@Tropic.spot_intro q4 q31 19 _ 29 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q43 q17 _ (@Tropic.Step.promo_cmp q4 q17 _ _ (Classical.byContradiction q201)) (Tropic.Step.cmp_z _ _ _ _ q88))) :); have q219 := (fun
     (q217 : Tropic.Good q4 false false (Scale.R.val (Ray.energy (X d u s)))) => Tropic.Step.cmp_link _ q43 _ _ (@Tropic.Step.promo_cmp q4 q17 _ _ (Classical.byContradiction q201)) (Tropic.Step.cmp_z _ _ _ _ q88)
     (@Tropic.Step.prod_right q4 q24 _ _ rfl q217) :); have q245 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 17 q24 29 rfl rfl) _ _ q114 (Classical.byContradiction q206) q209 (Tropic.Mag.twoMark q4 q5) :); have q277 := (fun
     (q251 : ¬Tropic.Cmp q4 (Scale.v G) q21 q6) => have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 26 q21 29 rfl rfl) q251 q10 _ (Tropic.Mag.plus _ _ _ _ q255 _ q272)
     (@Tropic.checked q4 q31 _ 29 rfl rfl) :); have q276 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q273 q275) (@Tropic.Mag.forceOut q4 q31 _ q12 q6 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q17 _
     (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) q88 q10 _ (@Tropic.Mag.weak q4 q31 _ _ q17 _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) q6 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) (@Scale.R.mod G _) (Tropic.Step.cmp_z _ _ _ _ q88)
     (@Tropic.Mag.leftMark q4 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q253))) (@Tropic.checked q4 q31 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q276 :) :); have q278 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q21)
     (Classical.byContradiction q277) :); have q279 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q6 q30) (@Iff.refl _) q278 :); have q280 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.ofMul q4 q31 q24 _
     (Tropic.spot_intro q4 q31 17 q24 29 rfl rfl) _ _ q216 _ _ (@Tropic.spot_intro q4 q31 19 _ 29 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q43 q17 _ (@Tropic.Step.promo_cmp q4 q17 _ _ (Classical.byContradiction q201))
     (Tropic.Step.cmp_z _ _ _ _ q88))) :); have q281 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q31 _ _ q212) _ q280 :); have q282 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q31 _ _ (@Tropic.Mag.times q4 q31 _ _ q55 2) _
     (@Tropic.Mag.strong q4 q31 _ q12 q6 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q17 _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) q88 q10)) _ q281 :); have q286 := (fun (q250 : Tropic.Cmp q4 q43 q22 q30) =>
     have q283 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q31 _ q43 q17 _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q31 19 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q4 q17 _ _ (Classical.byContradiction q201))
     (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.plus q4 q31 _ _ (@Tropic.Mag.weak q4 q31 _ q43 q24 _ (Tropic.spot_intro q4 q31 17 q24 29 rfl rfl) _ _ q114 (Classical.byContradiction q206) q209
     (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.times q4 q31 _ _ (@Tropic.Mag.weak q4 q31 _ q43 q22 _ (Tropic.spot_intro q4 q31 15 q22 29 rfl rfl) q30 _ (Tropic.spot_intro q4 q31 27 q30 29 rfl rfl) q250 q211 (Tropic.Mag.twoMark q4
     (Scale.v G))) 2)) :); have q284 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q31 _ _ (@Tropic.Mag.strong q4 q31 _ _ q30 _ (Tropic.spot_intro q4 q31 27 q30 29 rfl rfl) q6 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q279
     (Tropic.Step.cmp_link _ _ _ _ q250 q211)) _ (@Tropic.Mag.weak q4 q31 _ _ _ _ q216 q6 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) (@Scale.R.mod G _) q219 (@Tropic.Mag.rootMark q4 _))) _ q283 :);
     have q285 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 27 q30 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q279 (Tropic.Step.cmp_link _ _ _ _ q250 q211) _ (Tropic.Mag.plus _ _ _ _ q282 _ q284)
     (@Tropic.checked q4 q31 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q285 :) :); have q287 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q31 27 q30 29 rfl rfl) q286 :); have q291 := (fun
     (q246 : ¬Tropic.Cmp q4 q43 q22 q11) => have q248 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) q246 :); have q249 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 8))) q248 2 :); have q288 := (Tropic.Lin.plus _ _ _ _ _ q249 (Tropic.Pack.spot (Nat.pow 29 27)) q287 :); have q289 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q22 _ q247) _ q288 :);
     (Tropic.Lin.finish q4 q31 false q22 true (Tropic.Pack.spot (Nat.pow 29 15)) (Tropic.spot_intro q4 q31 15 q22 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 29 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 8)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 27)) (Tropic.Pack.spot (Nat.pow 29 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 26)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) 2) (Tropic.Pack.spot (Nat.pow 29 27)))) q289 0
     (@Tropic.checked q4 q31 _ 29 rfl rfl) q211 :) :); have q292 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 15 q22 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) (Classical.byContradiction q291) q211
     (Tropic.Mag.twoMark q4 q5) :); have q305 := (fun (q293 : ¬Tropic.Cmp q4 q43 q25 q17) => have q297 := (Tropic.Mag.strong _ _ (Tropic.Mag.join q4 q12 q11) _ _ _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q31 20 q25 29 rfl rfl) q293 (Tropic.Step.cmp_z _ _ _ _ q88) :); have q298 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q296 4) _ q297 :); have q299 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q31 _ _
     (@Tropic.Mag.ofUnit q4 q31 _ _ q54) _ (@Tropic.Mag.ofUnit q4 q31 _ _ q133)) _ (Tropic.Mag.plus _ _ _ _ q294 _ q298) :); have q300 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) q88 q10 _ q299 (@Tropic.checked q4 q31 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q300 q303) :) :); have q306 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q31 20 q25 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) (Classical.byContradiction q305) q153 (Tropic.Mag.twoMark q4 q5) :); have q307 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q292 2) _ q306 :); have q308 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q31 q5 _ (@Tropic.Mag.strong q4 q31 q5 q5 q6 _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q11 _
     (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) q99 q10) _ (@Tropic.Mag.weak q4 q31 q5 q43 q17 _ (Tropic.spot_intro q4 q31 6 q17 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q31 19 _ 29 rfl rfl) (@Tropic.Step.promo_cmp q4 q17 _ _
     (Classical.byContradiction q201)) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q4 q5))) _ (Tropic.Mag.plus _ _ _ _ q245 _ q307) :); have q318 := (fun (q110 : Tropic.Promo q4 true q5 q15) =>
     have q229 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q110) q92 :); have q230 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 13 q15 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 14 q20 29 rfl rfl)
     (Tropic.Step.cost_lb q4 q15) q229 (Tropic.Mag.rootMark q4 q43) :); have q231 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 13 q15 29 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q110) q92 (Tropic.Mag.rootMark q4 q43) :); have q236 := (fun (q220 : Tropic.Cmp q4 q43 q20 q6) => have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q31 14 q20 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q220 q224 (Tropic.Mag.rootMark q4 q43) :); have q226 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q31 14 q20 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q221 _ q225)
     (@Tropic.checked q4 q31 _ 29 rfl rfl) :); have q227 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q4 q31 14 q20 29 rfl rfl) q226 :); have q228 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q54) _ q227 :);
     have q232 := (Tropic.Mag.plus _ _ _ _ q228 _ (Tropic.Mag.plus _ _ _ _ q230 _ q231) :); have q235 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) q233 q10 _ q232 q234 :); (Tropic.Mag.finish _ _ q235 :) :); have q237 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 14 q20 29 rfl rfl) _ _
     (Tropic.spot_intro q4 q31 13 q15 29 rfl rfl) (Tropic.Step.cost_ub _ _ q236) q224 (Tropic.Mag.twoMark q4 q5) :); have q310 := (fun (q113 : Tropic.Cmp q4 q43 q15 q5) => have q239 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q237 _ q238) _ (@Tropic.Mag.plus q4 q31 q5 _ (@Tropic.Mag.weak q4 q31 q5 q43 q5 _ (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) _ _ (@Tropic.spot_intro q4 q31 7 _ 29 rfl rfl) (Tropic.Step.cost_lb q4 q5) q92
     (Tropic.Mag.twoMark q4 q5)) _ (@Tropic.Mag.weak q4 q31 q5 q43 q15 _ (Tropic.spot_intro q4 q31 13 q15 29 rfl rfl) q5 _ (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) q113 q229 (Tropic.Mag.twoMark q4 q5))) :);
     have q240 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q31 14 q20 29 rfl rfl) _ q239 (@Tropic.checked q4 q31 _ 29 rfl rfl) :); have q242 := (Tropic.Mag.weak _ _ _ _ _ _ q216 _ _
     (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q241 q219 q240 :); have q243 := (Tropic.Mag.plus _ _ _ _ q242 _ (@Tropic.Mag.ofUnit q4 q31 q5 _ (@Tropic.Mag.negUnit q4 q31 _ q133)) :); have q244 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q213 _ q214) _ (Tropic.Mag.plus _ _ _ _ q215 _ q243) :); have q309 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 8 q11 29 rfl rfl) q99 q10 _
     (Tropic.Mag.plus _ _ _ _ q244 _ q308) (@Tropic.checked q4 q31 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q309 :) :); have q311 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) q310 :);
     have q315 := (fun (q111 : ¬Tropic.Promo q4 false q15 q16) => have q312 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q31 0 q16 29 rfl rfl) q111 :); have q313 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))) q311 (Tropic.Pack.spot (Nat.pow 29 0)) q312 :); (Tropic.Lin.finish q4 q31 true q15 true (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.spot_intro q4 q31 13 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))
     (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Lin.plus _ _ _ _ _ q112 _ q313) 0 (@Tropic.checked q4 q31 _ 29 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q110) :) :); have q316 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q315) :); have q317 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 0 q16 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q108 (Tropic.Step.cmp_link _ q43 _ _ q316 q229) _
     (@Tropic.Mag.plus q4 q31 _ _ (@Tropic.Mag.plus q4 q31 _ _ q55 _ (@Tropic.Mag.scaleLB q4 q31 _ q15 _ (Tropic.spot_intro q4 q31 14 q20 29 rfl rfl))) _ (@Tropic.Mag.plus q4 q31 _ _ (@Tropic.Mag.weak q4 q31 _ q43 q20 _
     (Tropic.spot_intro q4 q31 14 q20 29 rfl rfl) q15 _ (Tropic.spot_intro q4 q31 13 q15 29 rfl rfl) (Tropic.Step.cost_ub _ _ q236) q224 (Tropic.Mag.twoMark q4 (Scale.v G))) _ (@Tropic.Mag.weak q4 q31 _ q43 q15 _
     (Tropic.spot_intro q4 q31 13 q15 29 rfl rfl) q16 _ (Tropic.spot_intro q4 q31 0 q16 29 rfl rfl) q316 q229 (Tropic.Mag.twoMark q4 (Scale.v G))))) (@Tropic.checked q4 q31 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q317 :) :);
     have q319 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q31 13 q15 29 rfl rfl) q318 :); have q324 := (fun (q109 : ¬Tropic.Promo q4 true q5 q16) => have q320 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q4 q31 0 q16 29 rfl rfl) q109 :); have q321 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q319 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q320 :);
     have q322 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q31 _ q5 _ (@Tropic.Lin.radd q4 q31 q16 _ (@Tropic.spot_intro q4 q31 0 q16 29 rfl rfl) q15 _ (@Tropic.spot_intro q4 q31 13 q15 29 rfl rfl) q5 _
     (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) (@Tropic.Op.subRow q4 q5 q15))) _ q321 :); (Tropic.Lin.finish q4 q31 true q5 true (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) q322 0 (@Tropic.checked q4 q31 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))) :) :);
     have q325 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q324) :); have q327 := (Tropic.Mag.weak _ _ _ q43 _ _ (Tropic.spot_intro q4 q31 2 q5 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 0 q16 29 rfl rfl) q325 q92
     (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q329 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q31 0 q16 29 rfl rfl) _ _ (Tropic.spot_intro q4 q31 1 q6 29 rfl rfl) q108 (Tropic.Step.cmp_link _ q43 _ _ q325 q92) _
     (Tropic.Mag.plus _ _ _ _ q326 _ q327) q328 :); (Tropic.Mag.finish _ _ q329 :)
   exact Classical.byContradiction q330)

set_option maxHeartbeats 4000000 in
/-- In pairing with tester, replace current item by active-bank
average (`prefix_avg` then pairing formula). -/
theorem Predict.avgX (h : d.Predict i Z) (l : d.Late f)
    (n : (hval i : ℝˢ) ≼ₐ[Q 505000000] 1)
    (z : Z.Mild (jGoal G)) (s) :
    (d.X (ipair live i) s).pair Z =ₐ[jGoal G] (d.M live s).pair Z := by
  have eq : (d.X (ipair live i) s).pair Z =ₐ[jGoal G]
      ravg (fun k => (d.X (ipair live k) s).pair Z) := by
    apply prefix_avg _ _ _ n
    · intro k ge
      obtain ⟨a,y,b⟩ := h.moves k ge
      rw [← Ray.pull_pair a]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3 qi4
       let q2 := Ray.pair (Ray.pull a (X d (ipair live i) s)) (Ray.pull a Z)
       let q3 := Ray.pair (X d (ipair live k) s) Z
       let q4 := Q 505000000
       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
       let q8 := Tropic.Step.one q7
       have q9 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
       have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Q 509000000) q8) (@Iff.refl _) (Q_gap q9)
       let q11 := Scale.v polish
       have q12 := Tropic.Step.cmp_link q7 q11 (Q 509000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
       have q13 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
       have q14 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509000000) (Q 510000000) q8) (@Iff.refl _) (Q_gap q13)
       let q15 := Scale.R.val (Scale.res G q4)
       let q16 := q4 - q15
       let q17 := Tropic.Step.cost q7 q15
       let q18 := Tropic.Step.cost q7 q11
       let q19 := Scale.R.val (Scale.res G q11)
       have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q21 := Tropic.Op.sub q7 2 q11
       let q22 := Scale.R.val q2 - Scale.R.val q3
       let q23 := q11 - q19
       let q24 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q8) (Tropic.fork q7 2 (fun h => q17) fun h => q15)) (Tropic.fork q7 5
                                          (Tropic.fork q7 4 (fun h => Q 510000000) fun h => q4) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q4) fun h => Q 509000000))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h =>
         Tropic.Step.cost q7 (Q 509000000)) fun h => q18) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q19) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q11) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
         (Tropic.fork q7 15 (fun h => q23) fun h => 2)))) }
       have q25 := Tropic.spot_intro q7 q24 4 (Q 510000000) 15 rfl rfl
       have q26 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
       have q27 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26)
       have q28 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q27
       have q29 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
       have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q25 q14 q12 _ q28 q29
       have q33 := fun (q31 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q4 true q31)
       let q34 := Tropic.Step.two q7
       have q35 := Tropic.spot_intro q7 q24 6 (Tropic.Step.cost q7 q4) 15 rfl rfl
       have q36 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
       have q37 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q7 q4) q33 q36
       have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q4 _ (@Tropic.spot_intro q7 q24 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q4 q26)) _ q37
       have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl))) _ q38
       have q41 := Tropic.spot_intro q7 q24 7 (Q 509000000) 15 rfl rfl
       have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl))) _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.marked q7 q24 _ _ _
         (@Tropic.spot_intro q7 q24 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26))) _ (@Tropic.Mag.weak q7 q24 _ q34 _ _ q41 _ _ (@Tropic.spot_intro q7 q24 8 _ 15 rfl rfl) (@Tropic.Step.cost_lb q7 _)
         (Tropic.Step.cmp_z _ _ _ _ q10) q36))
       have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q42 (@Tropic.checked q7 q24 _ 15 rfl rfl)
       have q45 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q5 q12 _ q39
         (@Tropic.checked q7 q24 _ 15 rfl rfl) :); have q44 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q40) q43 :); (Tropic.Mag.finish _ _ q44 :)
       have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q45)
       have q47 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q46
       have q49 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q16 _ (@Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q4 _
         (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q15)))
       have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Op.subRow q7 q11 q19)
       have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzPlus q7 q24 _ (@Tropic.Lin.rscale q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
         (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
       have q56 := fun (q54 : ¬Tropic.Good q7 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q54)
       have q57 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (Classical.byContradiction q56)
       have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q57 2
       have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q53) _ q58
       have q63 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G))
       have q64 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q63)
       have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q25 q14 q12 _ q64 q29
       have q67 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl)
       have q68 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q67)
       have q71 := fun (q69 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q69)
       have q76 := fun (q66 : Tropic.Cmp q7 q34 q18 q8) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q66 q71 (Tropic.Mag.twoMark q7 q4) :);
         have q73 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q68 _ q72) (@Tropic.checked q7 q24 _ 15 rfl rfl) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _
         (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q73 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q74
         (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :)
       have q77 := Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_ub _ _ q76) q71
       have q78 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q77 (@Tropic.Mag.leftMark q7 _ _ _ q63)
       have q81 := fun (q62 : ¬Tropic.Cmp q7 (Scale.v G) q11 q8) => have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q62 q12 _ q78
         (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q79) :)
       have q82 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q81)
       have q83 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q23) (@Iff.refl _) q82
       have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.rscale q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2))) _
         (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl)
         (@Tropic.Op.subRow q7 _ q11)))
       have q90 := fun (q86 : Tropic.Cmp q7 q34 q11 q8) => have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ (@Tropic.Mag.plus q7 q24 q4 _ q68 _ (@Tropic.Mag.plus q7 q24 q4 _
         (@Tropic.Mag.weak q7 q24 q4 q34 q18 _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q71 (Tropic.Mag.twoMark q7 q4)) _
         (@Tropic.Mag.weak q7 q24 q4 q34 q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q86 q77 (Tropic.Mag.twoMark q7 q4)))) (@Tropic.checked q7 q24 _ 15 rfl rfl) :);
         have q88 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q87 :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q88 (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :)
       have q91 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q90
       have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q91 2
       have q97 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q24 _ (@Tropic.Lin.rscale q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
         (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
       have q99 := @Iff.mp _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 2 q11) (Scale.two_le (QS 509000000))
       have q100 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q99
       have q103 := fun (q96 : ¬Tropic.Promo q7 true q8 q11) => have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q96 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 15 12))) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q100 :); (Tropic.Lin.finish q7 q24 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q101) 1
                                                                                                 (@Tropic.checked q7 q24 _ 15 rfl rfl) (Tropic.Step.pos_one q7) :)
       have q104 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q103)
       have q106 := fun (q84 : ¬Tropic.Cmp q7 q34 q11 q21) => have q93 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q84 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ q92 (Tropic.Pack.spot
         (Nat.pow 15 13)) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q85) _ q94 :);
         (Tropic.Lin.finish q7 q24 true q11 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
            (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 13)))) q95 0
            (@Tropic.checked q7 q24 _ 15 rfl rfl) q104 :)
       have q107 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q77
       have q109 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q67)
       have q110 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl)
       have q111 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q71 (Tropic.Mag.twoMark q7 (Scale.v G))
       have q115 := fun (q61 : Tropic.Promo q7 true q21 q23) => have q108 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) q107 :); have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q7 q24 _ _
         (@Tropic.Mag.weak q7 q24 _ q34 q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) (Classical.byContradiction q106) q77 (Tropic.Mag.twoMark q7 (Scale.v G))) _
         (@Tropic.Mag.weak q7 q24 _ q34 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q23 _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) q107 (Tropic.Mag.twoMark q7 (Scale.v G)))) :);
         have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) _ q112 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) _ _
         (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q83 q108 _ q113 (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :)
       have q116 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) q115
       have q120 := fun (q118 : Tropic.Good q7 true false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q77 (Tropic.Step.sign_zero _ _ q118 q99)
       have q122 := fun (q51 : ¬Tropic.Promo q7 true q21 q19) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) q51 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 15 11))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q116 :); (Tropic.Lin.finish q7 q24 true q21 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))))
                                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q117) 0 (@Tropic.checked q7 q24 _ 15 rfl rfl) q120 :)
       have q123 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122)
       have q124 := Tropic.spot_intro q7 q24 10 (Tropic.Step.cost q7 q19) 15 rfl rfl
       have q125 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q4 q19)
       have q126 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) _ _ q124 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_link _ q34 _ _ q123 q107) q125
       have q127 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q19 _ (@Tropic.spot_intro q7 q24 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ q4 q19 (@Tropic.Mag.rootMark q7 _))) _ q126
       have q128 := Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q18 _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl)
         (Tropic.Step.cost_ub _ _ q76) q71 q125) _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl)
         (Classical.byContradiction q106) q77 q125) _ (@Tropic.Mag.weak q7 q24 _ q34 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q19 _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) q123 q107 q125)))
       have q129 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ q128 (@Tropic.checked q7 q24 _ 15 rfl rfl)
       have q130 := Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q129
       have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q130 (@Tropic.checked q7 q24 _ 15 rfl rfl)
       have q133 := @Spot.X _ qi1 _ _ _ qi2 qi3 qi4 _ pos _ _ _ _ b s
       have q134 := @X_beam _ qi1 κ C (room Ω pos) d (ipair live i) s
       have q135 := @pull_mild _ _ _ _ qi2 qi3 qi4 _ pos _ _ (Bay.Cal.mild (Bay.Beam.fst q134)) a
       have q136 := Bay.Cal.mild (@cal _ qi1 _ _ _ qi2 qi3 qi4 _ pos _ _ _ h)
       have q137 := Ray.Near.pair q133 y q135 (@pull_mild _ _ _ _ qi2 qi3 qi4 _ pos _ _ q136 a)
       have q139 := fun (q132 : Tropic.Cmp q7 q19 q8 q22) => Iff.mp (@Iff.refl _) q137 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q132)
       have q144 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q67)
       have q147 := fun (q145 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q145)
       have q156 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q12
       have q159 := fun (q154 : Tropic.Promo q7 true q4 q16) => have q155 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q154) q33 :); have q157 := (Tropic.Mag.weak _ _ _ q34 _ _
         (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q154) q33 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q47 q155 _ (Tropic.Mag.plus _ _ _ _ q156 _ q157) (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q158 :)
       have q160 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q159
       have q164 := fun (q152 : ¬Tropic.Promo q7 true q4 q15) => have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q152 :); have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 15 3))) q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q160 :); have q162 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q4 _ (@Tropic.Lin.radd q7 q24 q16 _
         (@Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q15))) _ q161 :);
         (Tropic.Lin.finish q7 q24 true q4 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
            (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q162 0
            (@Tropic.checked q7 q24 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _))) :)
       have q165 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q164)
       have q166 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_link _ q34 _ _ q165 q33)
         (Tropic.Mag.rootMark q7 q34)
       have q167 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q165 q33 (Tropic.Mag.rootMark q7 q34)
       have q169 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q4 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
       have q170 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
       have q172 := fun (q143 : Tropic.Cmp q7 q34 q17 q8) => have q148 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q143 q147 (Tropic.Mag.rootMark q7 q34) :);
         have q149 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q144 _ q148) (@Tropic.checked q7 q24 _ 15 rfl rfl) :); have q150 := (Tropic.Mag.marked _ _ _ _ _
         (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) q149 :); have q151 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q67) _ q150 :); have q168 := (Tropic.Mag.plus _ _ _ _ q151 _ (Tropic.Mag.plus _ _ _ _ q166 _ q167) :);
         have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q169 q12 _ q168 q170 :); (Tropic.Mag.finish _ _ q171 :)
       have q173 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) (Tropic.Step.cost_ub _ _ q172) q147 q125
       have q174 := Tropic.Mag.plus _ _ _ _ q173 _ (@Tropic.Mag.marked q7 q24 _ q4 _ q35 (@Tropic.Mag.leftMark q7 _ q4 q19 (@Tropic.Mag.rootMark q7 _)))
       have q184 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q164)
       have q190 := fun (q1 : ¬AlmostEq (jGoal G) q2 q3) => have q141 := (fun (q140 : ¬Grow (jGoal G) 1 (q2 - q3)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q140) :); have q142 := (@Iff.mp _ (Tropic.Cmp q7 q15 q8 q22) (@RTrop.grow G _ _ _)
         (Classical.byContradiction q141) :); have q180 := (fun (q50 : Tropic.Cmp q7 q34 q15 q4) => have q175 := (Tropic.Mag.plus _ _ _ _ q174 _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q4 _
         (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q7 q4) q33 q125) _ (@Tropic.Mag.weak q7 q24 _ q34 q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q50
         (Tropic.Step.cmp_link _ q34 _ _ q165 q33) q125)) :); have q176 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ q175 (@Tropic.checked q7 q24 _ 15 rfl rfl) :);
         have q177 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 14 q22 15 rfl rfl) q142 q12 q176 :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q7 q24 14 q22 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q139 (Tropic.Step.cmp_link _ _ _ _ q142 q12) _ q177 (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
         (Tropic.Mag.joinOut _ _ _ _ q131 q178) :) :); have q181 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q180 :); have q186 := (fun (q48 : ¬Tropic.Promo q7 false q15 q16) =>
         have q182 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q48 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q181 (Tropic.Pack.spot
         (Nat.pow 15 0)) q182 :); (Tropic.Lin.finish q7 q24 true q15 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0))))
         (Tropic.Lin.plus _ _ _ _ _ q49 _ q183) 0 (@Tropic.checked q7 q24 _ 15 rfl rfl) q184 :) :); have q187 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q186) :); have q188 := (Tropic.Step.cmp_link _ q34 _ _ q187
         (Tropic.Step.cmp_link _ q34 _ _ q165 q33) :); have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q47 q188 _ (@Tropic.Mag.plus q7 q24 _ _
         (@Tropic.Mag.plus q7 q24 _ _ q109 _ (@Tropic.Mag.scaleLB q7 q24 _ q15 _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl))) _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q17 _
         (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) (Tropic.Step.cost_ub _ _ q172) q147 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q24 _ q34 q15 _
         (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q16 _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q187 (Tropic.Step.cmp_link _ q34 _ _ q165 q33) (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q24 _ 15 rfl rfl) :);
         (Tropic.Mag.finish _ _ q189 :)
       exact Classical.byContradiction q190)
    · exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_pair J) (Plot.app (Plot.app (legal_X d J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2)
        (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) live) J) ‹Plot x›))) (legal_auto s J))) (legal_auto Z J)
    · intro k; (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 qi3 qi4
                let q2 := X d (ipair live k) s
                let q3 := Ray.pair q2 Z
                have q5 := @Scale.instIsStrictOrderedRingR G
                let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                let q7 := Tropic.Step.one q6
                have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                let q10 := Scale.res G (Q 505000000)
                let q11 := q3 ^ 2
                let q12 := Ray.energy q2
                let q13 := q12 * Ray.energy Z
                let q14 := Tropic.Op.sub q6 q11 q13
                let q15 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => q11)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q12) fun h => Ray.energy Z)
                  (Tropic.fork q6 5 (fun h => q13) fun h => q14)) }
                have q18 := Tropic.spot_intro q6 q15 4 (Ray.energy Z) 17 rfl rfl
                have q21 := @Iff.mp _ (Tropic.Good q6 true true q14) (Tropic.Op.leSub q6 q11 q13) (@Ray.cs G κ C (room Ω pos) q2 Z)
                have q22 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q15 6 q14 17 rfl rfl) q21
                have q49 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))))) 17 rfl rfl
                have q51 := fun (q1 : ¬Grow (jGoal G) q3 1) => have q16 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q15 1 q3 17 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q11 17 rfl rfl) _ (@Eq.refl (Scale.R G) q11)
                  (Tropic.Step.cmp_z q6 q10 q3 q7 q1) :); have q17 := (Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q16) :); have q27 := (fun (q25 : Tropic.Good q6 true true q11) => Tropic.Step.cmp_z q6 q10 q3 q7 q1 (@Iff.mp _ _
                  (@Tropic.Step.pow_zero_link q6 q3 q11 1 (@Eq.refl (Scale.R G) q11)) (@Tropic.Step.sign_zero q6 q11 (@Tropic.Step.pow_even q6 q3 q11 1 (@Eq.refl (Scale.R G) q11)) q25)) :); have q29 := (fun (q19 : ¬Tropic.Cmp q6
                  (Tropic.Step.two q6) q11 q13) => have q20 := (Tropic.Lin.ofSmall q6 q15 true q11 true q13 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q6 q15 5 q13 17 rfl rfl) q19 :); have q23 := (Tropic.Lin.plus _ _ _ _
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q22 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ q11 _ (@Tropic.Lin.radd q6 q15 q14 _
                  (@Tropic.spot_intro q6 q15 6 q14 17 rfl rfl) q13 _ (Tropic.spot_intro q6 q15 5 q13 17 rfl rfl) q11 _ (Tropic.spot_intro q6 q15 2 q11 17 rfl rfl) (@Tropic.Op.subRow q6 q11 q13))) _ q23 :);
                  (Tropic.Lin.finish q6 q15 true q11 true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q6 q15 2 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
                  (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q24 0
                  (@Tropic.checked q6 q15 _ 17 rfl rfl) q27 :) :); have q32 := (fun (q30 : Tropic.Good q6 false false q11) => Tropic.Step.cmp_z q6 q10 q3 q7 q1 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q3 q11 1 (@Eq.refl
                  (Scale.R G) q11)) q30) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32 :); have q34 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q15 3 q12 17 rfl rfl) _ _ q18 _ _
                  (Tropic.spot_intro q6 q15 5 q13 17 rfl rfl) (@Eq.refl (Scale.R G) q13) q33 :); have q35 := (Tropic.Mag.ofUnit _ _ q10 _ q34 :); have q36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q6 _ _ _ q7 _
                  (@Tropic.spot_intro q6 _ 0 q7 17 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 17 rfl rfl) q1 q9) _ (Tropic.Mag.plus _ _ _ _ q17 _ q35) :); have q40 := (fun (q37 : Tropic.Good q6 false false q12) =>
                  have q38 := (Tropic.Step.prod_left q6 q12 (Ray.energy Z) q13 rfl q37 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32 q38 :) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q6 q15 3 q12 17 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q7 17 rfl rfl) (@Late.X_j _ qi1 _ _ _ _ _ l (ipair live k) s) q40 (Tropic.Mag.rootMark q6 q10) :); have q45 := (fun
                  (q42 : Tropic.Good q6 false false (Ray.energy Z)) => have q43 := (Tropic.Step.prod_right q6 q12 (Ray.energy Z) q13 rfl q42 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32 q43 :) :);
                  have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q6 q15 0 q7 17 rfl rfl) z q45 (Tropic.Mag.rootMark q6 q10) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 q11 17 rfl rfl) _ _
                  (Tropic.spot_intro q6 q15 5 q13 17 rfl rfl) (Classical.byContradiction q29) q32 (Tropic.Mag.twoMark q6 q10) :); have q48 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q46 _ q47) :);
                  have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q3 17 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q36 _ q48) q49 :); (Tropic.Mag.finish _ _ q50 :)
                exact Classical.byContradiction q51)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := Ray.pair (X d (ipair live i) s) Z
   let q3 := Ray.pair (M d live s) Z
   let q4 := Q 505000000
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q9 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
   have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Q 509000000) q8) (@Iff.refl _) (Q_gap q9)
   let q11 := Scale.v polish
   have q12 := Tropic.Step.cmp_link q7 q11 (Q 509000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
   have q13 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q14 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509000000) (Q 510000000) q8) (@Iff.refl _) (Q_gap q13)
   let q15 := Scale.R.val (Scale.res G q4)
   let q16 := q4 - q15
   let q17 := Tropic.Step.cost q7 q15
   let q18 := Tropic.Step.cost q7 q11
   let q19 := Scale.R.val (Scale.res G q11)
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q21 := Tropic.Op.sub q7 2 q11
   have q22 := instHFiniteHFin N
   let q23 := Scale.R.val (ravg fun i => Ray.pair (X d (ipair live i) s) Z)
   let q24 := Scale.R.val q3 - q23
   let q25 := Scale.R.val q2 - Scale.R.val q3
   let q26 := q11 - q19
   let q27 := Scale.R.val q2 - q23
   let q28 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q8) (Tropic.fork q7 2 (fun h => q17) (Tropic.fork q7 3 (fun h => q15) fun h =>
                                      Q 510000000))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q4) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q4) fun h => Q 509000000)) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 (Q 509000000))
                                      (Tropic.fork q7 9 (fun h => q18) fun h => Tropic.Step.cost q7 q19)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q19) fun h => q11) (Tropic.fork q7 13 (fun h => q21)
     (Tropic.fork q7 14 (fun h => q24) fun h => q25))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q26) (Tropic.fork q7 17 (fun h => 2) fun h => Scale.R.val q3)) (Tropic.fork q7 19 (fun h => Scale.R.val q2) (Tropic.fork q7 20 (fun h =>
     q27) fun h => q23)))) }
   have q29 := Tropic.spot_intro q7 q28 4 (Q 510000000) 15 rfl rfl
   have q30 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
   have q31 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
   have q32 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q31
   have q33 := Tropic.checked q7 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
   have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q29 q14 q12 _ q32 q33
   have q37 := fun (q35 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q4 true q35)
   let q38 := Tropic.Step.two q7
   have q39 := Tropic.spot_intro q7 q28 6 (Tropic.Step.cost q7 q4) 15 rfl rfl
   have q40 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
   have q41 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q7 q4) q37 q40
   have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q28 _ q4 _ (@Tropic.spot_intro q7 q28 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q4 q30)) _ q41
   have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q28 _ _ (@Tropic.Mag.ofOne q7 q28 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl))) _ q42
   have q45 := Tropic.spot_intro q7 q28 7 (Q 509000000) 15 rfl rfl
   have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q28 _ _ (@Tropic.Mag.ofOne q7 q28 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl))) _ (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.marked q7 q28 _ _ _
     (@Tropic.spot_intro q7 q28 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30))) _ (@Tropic.Mag.weak q7 q28 _ q38 _ _ q45 _ _ (@Tropic.spot_intro q7 q28 8 _ 15 rfl rfl) (@Tropic.Step.cost_lb q7 _)
     (Tropic.Step.cmp_z _ _ _ _ q10) q40))
   have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q45 q10 q12 _ q46 (@Tropic.checked q7 q28 _ 15 rfl rfl)
   have q49 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) q5 q12 _ q43
     (@Tropic.checked q7 q28 _ 15 rfl rfl) :); have q48 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q44) q47 :); (Tropic.Mag.finish _ _ q48 :)
   have q50 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q49)
   have q51 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q50
   have q53 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.radd q7 q28 q16 _ (@Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q4 _
     (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q15)))
   have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q28 16 q26 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 11 q19 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) (Tropic.Op.subRow q7 q11 q19)
   have q57 := Tropic.Lin.rzPlus _ _ _ q56 _ (@Tropic.Lin.rzPlus q7 q28 _ (@Tropic.Lin.rscale q7 q28 _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
     (@Tropic.Lin.radd q7 q28 q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
   have q60 := fun (q58 : ¬Tropic.Good q7 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q58)
   have q61 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (Classical.byContradiction q60)
   have q62 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q61 2
   have q63 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q57) _ q62
   have q67 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G))
   have q68 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q67)
   have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q29 q14 q12 _ q68 q33
   have q71 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q28 _ (@Tropic.Lin.rscale q7 q28 _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
     (@Tropic.Lin.radd q7 q28 q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
   have q73 := @Iff.mp _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 2 q11) (Scale.two_le (QS 509000000))
   have q74 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q73
   have q77 := fun (q70 : ¬Tropic.Promo q7 true q8 q11) => have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) q70 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 12))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q74 :); (Tropic.Lin.finish q7 q28 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q75) 1 (@Tropic.checked q7 q28 _ 15 rfl rfl) (Tropic.Step.pos_one q7) :)
   have q78 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77)
   have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q38 _ _ q78 q12) (@Tropic.Mag.leftMark q7 _ _ _ q67)
   have q82 := fun (q66 : ¬Tropic.Cmp q7 (Scale.v G) q11 q8) => have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) q66 q12 _ q79
     (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q80) :)
   have q83 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q82)
   have q84 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q26) (@Iff.refl _) q83
   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.rscale q7 q28 _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2))) _
     (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.radd q7 q28 q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
   have q88 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl)
   have q89 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q88)
   have q93 := fun (q91 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q91)
   have q98 := fun (q90 : Tropic.Cmp q7 q38 q18 q8) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q90 q93 (Tropic.Mag.twoMark q7 q4) :);
     have q95 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q89 _ q94) (@Tropic.checked q7 q28 _ 15 rfl rfl) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _
     (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q45 q10 q12 _ q96
     (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :)
   have q99 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) (Tropic.Step.cost_ub _ _ q98) q93 (Tropic.Mag.twoMark q7 q4)
   have q105 := fun (q87 : Tropic.Cmp q7 q38 q11 q8) => have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q87 (Tropic.Step.cmp_link _ q38 _ _ q78 q12)
     (Tropic.Mag.twoMark q7 q4) :); have q101 := (Tropic.Mag.plus _ _ _ _ q89 _ (Tropic.Mag.plus _ _ _ _ q99 _ q100) :); have q102 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ q101
     (@Tropic.checked q7 q28 _ 15 rfl rfl) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q102 :);
     have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q45 q10 q12 _ q103 (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
   have q106 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q105
   have q107 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q106 2
   have q111 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q77)
   have q113 := fun (q85 : ¬Tropic.Cmp q7 q38 q11 q21) => have q108 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q85 :); have q109 := (Tropic.Lin.plus _ _ _ _ _ q107 (Tropic.Pack.spot
     (Nat.pow 15 13)) q108 :); have q110 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q86) _ q109 :);
     (Tropic.Lin.finish q7 q28 true q11 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 13)))) q110 0
        (@Tropic.checked q7 q28 _ 15 rfl rfl) q111 :)
   have q114 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) (Tropic.Step.cmp_link _ q38 _ _ q78 q12)
   have q116 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q88)
   have q117 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl)
   have q118 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) (Tropic.Step.cost_ub _ _ q98) q93 (Tropic.Mag.twoMark q7 (Scale.v G))
   have q122 := fun (q65 : Tropic.Promo q7 true q21 q26) => have q115 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q65) q114 :); have q119 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.plus q7 q28 _ _
     (@Tropic.Mag.weak q7 q28 _ q38 q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) (Classical.byContradiction q113) (Tropic.Step.cmp_link _ q38 _ _ q78 q12) (Tropic.Mag.twoMark q7
     (Scale.v G))) _ (@Tropic.Mag.weak q7 q28 _ q38 q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q26 _ (Tropic.spot_intro q7 q28 16 q26 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q65) q114 (Tropic.Mag.twoMark q7 (Scale.v G)))) :);
     have q120 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q116 _ q117) _ q119 :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 16 q26 15 rfl rfl) _ _
     (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q84 q115 _ q120 (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :)
   have q123 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 16 q26 15 rfl rfl) q122
   have q127 := fun (q125 : Tropic.Good q7 true false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) (Tropic.Step.cmp_link _ q38 _ _ q78 q12) (Tropic.Step.sign_zero _ _ q125 q73)
   have q129 := fun (q55 : ¬Tropic.Promo q7 true q21 q19) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 11 q19 15 rfl rfl) q55 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 11))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) q123 :); (Tropic.Lin.finish q7 q28 true q21 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 17)) 1)
                                                                                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
                                                                                             (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q63 _ q124) 0 (@Tropic.checked q7 q28 _ 15 rfl rfl) q127 :)
   have q130 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129)
   have q131 := Tropic.spot_intro q7 q28 10 (Tropic.Step.cost q7 q19) 15 rfl rfl
   have q132 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q4 q19)
   have q133 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 11 q19 15 rfl rfl) _ _ q131 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_link _ q38 _ _ q130 q114) q132
   have q134 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q28 _ q19 _ (@Tropic.spot_intro q7 q28 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ q4 q19 (@Tropic.Mag.rootMark q7 _))) _ q133
   have q135 := Tropic.Mag.plus _ _ _ _ q134 _ (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.weak q7 q28 _ q38 q18 _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q98) q93 q132) _ (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.weak q7 q28 _ q38 q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl)
     (Classical.byContradiction q113) (Tropic.Step.cmp_link _ q38 _ _ q78 q12) q132) _ (@Tropic.Mag.weak q7 q28 _ q38 q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q19 _ (Tropic.spot_intro q7 q28 11 q19 15 rfl rfl) q130 q114 q132)))
   have q136 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ q135 (@Tropic.checked q7 q28 _ 15 rfl rfl)
   have q137 := Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q136
   have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q45 q10 q12 _ q137 (@Tropic.checked q7 q28 _ 15 rfl rfl)
   have q140 := @Plays.M_pair _ qi1 _ _ _ _ _ (@Late.plays _ qi1 _ _ _ _ _ l) live s (@cal _ qi1 _ _ _ qi2 qi3 qi4 _ pos _ _ _ h)
   have q142 := fun (q139 : Tropic.Cmp q7 q19 q8 q24) => Iff.mp (@Iff.refl _) q140 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q139)
   have q144 := Tropic.spot_intro q7 q28 19 (Scale.R.val q2) 15 rfl rfl
   have q145 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q28 20 q27 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 21 q23 15 rfl rfl) _ _ q144 (Tropic.Op.subRow q7 (Scale.R.val q2) q23)
   have q146 := Tropic.Lin.rzPlus _ _ _ q145 _ (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.radd q7 q28 q24 _ (Tropic.spot_intro q7 q28 14 q24 15 rfl rfl) q23 _ (Tropic.spot_intro q7 q28 21 q23 15 rfl rfl) _ _
     (@Tropic.spot_intro q7 q28 18 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q23)))
   have q147 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.radd q7 q28 q25 _ (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 18 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 19 _ 15 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ q146
   have q151 := fun (q149 : Tropic.Cmp q7 q15 q8 q27) => Iff.mp (@Iff.refl _) eq (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q149)
   have q166 := Tropic.Mag.ofUnit _ _ q38 _ (Tropic.Mag.negUnit _ _ _ q88)
   have q169 := fun (q167 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q167)
   have q178 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q12
   have q181 := fun (q176 : Tropic.Promo q7 true q4 q16) => have q177 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q176) q37 :); have q179 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) _ _
     (Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q176) q37 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) _ _
     (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q51 q177 _ (Tropic.Mag.plus _ _ _ _ q178 _ q179) (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q180 :)
   have q182 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) q181
   have q186 := fun (q174 : ¬Tropic.Promo q7 true q4 q15) => have q175 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q174 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 3))) q175 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q182 :); have q184 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q28 _ q4 _ (@Tropic.Lin.radd q7 q28 q16 _
     (@Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q15))) _ q183 :);
     (Tropic.Lin.finish q7 q28 true q4 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
        (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q184 0
        (@Tropic.checked q7 q28 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _))) :)
   have q187 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q186)
   have q188 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_link _ q38 _ _ q187 q37) (Tropic.Mag.rootMark q7 q38)
   have q189 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q187 q37 (Tropic.Mag.rootMark q7 q38)
   have q191 := @Iff.mp _ (¬Tropic.Cmp q7 q38 q4 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q192 := Tropic.checked q7 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
   have q194 := fun (q165 : Tropic.Cmp q7 q38 q17 q8) => have q170 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q165 q169 (Tropic.Mag.rootMark q7 q38) :);
     have q171 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q166 _ q170) (@Tropic.checked q7 q28 _ 15 rfl rfl) :); have q172 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) q171 :); have q173 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q88) _ q172 :); have q190 := (Tropic.Mag.plus _ _ _ _ q173 _ (Tropic.Mag.plus _ _ _ _ q188 _ q189) :);
     have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) q191 q12 _ q190 q192 :); (Tropic.Mag.finish _ _ q193 :)
   have q195 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) (Tropic.Step.cost_ub _ _ q194) q169 q132
   have q196 := Tropic.Mag.plus _ _ _ _ q195 _ (@Tropic.Mag.marked q7 q28 _ q4 _ q39 (@Tropic.Mag.leftMark q7 _ q4 q19 (@Tropic.Mag.rootMark q7 _)))
   have q207 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q186)
   have q213 := fun (q1 : ¬AlmostEq (jGoal G) q2 q3) => have q153 := (fun (q152 : ¬Grow (jGoal G) 1 (q2 - q3)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q152) :); have q154 := (@Iff.mp _ (Tropic.Cmp q7 q15 q8 q25) (@RTrop.grow G _ _ _)
     (Classical.byContradiction q153) :); have q157 := (fun (q148 : Tropic.Cmp q7 q38 q25 q27) => have q155 := (Tropic.Step.cmp_link _ _ _ _ q148 (Tropic.Step.cmp_link _ _ _ _ q154 q12) :); have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q28 20 q27 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q151 q155 _ (@Tropic.Mag.plus q7 q28 q15 _ (@Tropic.Mag.weak q7 q28 q15 q15 q8 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q25 _
     (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) q154 q12 (@Tropic.Mag.rootMark q7 q15)) _ (@Tropic.Mag.weak q7 q28 q15 q38 q25 _ (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) q27 _ (Tropic.spot_intro q7 q28 20 q27 15 rfl rfl) q148
     (Tropic.Step.cmp_link _ _ _ _ q154 q12) (@Tropic.Mag.twoMark q7 q15))) (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q156 :) :); have q158 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q28 20 q27 15 rfl rfl) q157 :); have q163 := (fun (q143 : ¬Tropic.Cmp q7 q38 q25 q24) => have q159 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q28 14 q24 15 rfl rfl) q143 :);
     have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))) q158 (Tropic.Pack.spot (Nat.pow 15 14)) q159 :); have q161 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q25 _ q147) _ q160 :);
     (Tropic.Lin.finish q7 q28 false q25 true (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Pack.spot (Nat.pow 15 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 18))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))) (Tropic.Pack.spot (Nat.pow 15 14)))) q161 0 (@Tropic.checked q7 q28 _ 15 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q154 q12) :) :);
     have q164 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q163) (Tropic.Step.cmp_link _ _ _ _ q154 q12) :); have q203 := (fun (q54 : Tropic.Cmp q7 q38 q15 q4) => have q197 := (Tropic.Mag.plus _ _ _ _ q196 _
     (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.weak q7 q28 _ q38 q4 _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q7 q4) q37 q132) _ (@Tropic.Mag.weak q7 q28 _ q38 q15 _
     (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) q54 (Tropic.Step.cmp_link _ q38 _ _ q187 q37) q132)) :); have q198 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) _ q197 (@Tropic.checked q7 q28 _ 15 rfl rfl) :); have q199 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _
     (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) q154 q12 q198 :); have q200 := (Tropic.Mag.plus _ _ _ _ q199 _ (@Tropic.Mag.weak q7 q28 _ q38 q25 _ (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) q24 _
     (Tropic.spot_intro q7 q28 14 q24 15 rfl rfl) (Classical.byContradiction q163) (Tropic.Step.cmp_link _ _ _ _ q154 q12) q132) :); have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 14 q24 15 rfl rfl) _ _
     (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q142 q164 _ q200 (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q201) :) :); have q204 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) q203 :); have q209 := (fun (q52 : ¬Tropic.Promo q7 false q15 q16) => have q205 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) q52 :);
     have q206 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q204 (Tropic.Pack.spot (Nat.pow 15 0)) q205 :); (Tropic.Lin.finish q7 q28 true q15 true (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q206) 0 (@Tropic.checked q7 q28 _ 15 rfl rfl) q207 :) :);
     have q210 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q209) :); have q211 := (Tropic.Step.cmp_link _ q38 _ _ q210 (Tropic.Step.cmp_link _ q38 _ _ q187 q37) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q51 q211 _ (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.plus q7 q28 _ _ q116 _ (@Tropic.Mag.scaleLB q7 q28 _ q15 _
     (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl))) _ (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.weak q7 q28 _ q38 q17 _ (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q194) q169 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q28 _ q38 q15 _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q16 _ (Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) q210
     (Tropic.Step.cmp_link _ q38 _ _ q187 q37) (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q212 :)
   exact Classical.byContradiction q213)

set_option maxHeartbeats 4000000 in
theorem Predict.avgWind (h : d.Predict i Z) (l : d.Late f)
    (n : (hval i : ℝˢ) ≼ₐ[Q 505000000] 1)
    (z : Z.Mild (jGoal G)) (s) :
    (d.Wind (ipair live i) s).pair Z =ₐ[jGoal G] (d.Vane live s).pair Z := by
  have eq : (d.Wind (ipair live i) s).pair Z =ₐ[jGoal G]
      ravg (fun k => (d.Wind (ipair live k) s).pair Z) := by
    apply prefix_avg _ _ _ n
    · intro k ge
      obtain ⟨a,y,b⟩ := h.moves k ge
      rw [← Ray.pull_pair a]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3 qi4
       let q2 := Ray.pair (Ray.pull a (Wind d (ipair live i) s)) (Ray.pull a Z)
       let q3 := Ray.pair (Wind d (ipair live k) s) Z
       let q4 := Q 505000000
       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
       let q8 := Tropic.Step.one q7
       have q9 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
       have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Q 509000000) q8) (@Iff.refl _) (Q_gap q9)
       let q11 := Scale.v polish
       have q12 := Tropic.Step.cmp_link q7 q11 (Q 509000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
       have q13 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
       have q14 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509000000) (Q 510000000) q8) (@Iff.refl _) (Q_gap q13)
       let q15 := Scale.R.val (Scale.res G q4)
       let q16 := q4 - q15
       let q17 := Tropic.Step.cost q7 q15
       let q18 := Tropic.Step.cost q7 q11
       let q19 := Scale.R.val (Scale.res G q11)
       have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q21 := Tropic.Op.sub q7 2 q11
       let q22 := Scale.R.val q2 - Scale.R.val q3
       let q23 := q11 - q19
       let q24 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q8) (Tropic.fork q7 2 (fun h => q17) fun h => q15)) (Tropic.fork q7 5
                                          (Tropic.fork q7 4 (fun h => Q 510000000) fun h => q4) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q4) fun h => Q 509000000))) (Tropic.fork q7 11 (Tropic.fork q7 9 (Tropic.fork q7 8 (fun h =>
         Tropic.Step.cost q7 (Q 509000000)) fun h => q18) (Tropic.fork q7 10 (fun h => Tropic.Step.cost q7 q19) fun h => q19)) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q11) fun h => q21) (Tropic.fork q7 14 (fun h => q22)
         (Tropic.fork q7 15 (fun h => q23) fun h => 2)))) }
       have q25 := Tropic.spot_intro q7 q24 4 (Q 510000000) 15 rfl rfl
       have q26 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
       have q27 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26)
       have q28 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q27
       have q29 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
       have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q25 q14 q12 _ q28 q29
       have q33 := fun (q31 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q4 true q31)
       let q34 := Tropic.Step.two q7
       have q35 := Tropic.spot_intro q7 q24 6 (Tropic.Step.cost q7 q4) 15 rfl rfl
       have q36 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
       have q37 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q7 q4) q33 q36
       have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q4 _ (@Tropic.spot_intro q7 q24 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q4 q26)) _ q37
       have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl))) _ q38
       have q41 := Tropic.spot_intro q7 q24 7 (Q 509000000) 15 rfl rfl
       have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q24 _ _ (@Tropic.Mag.ofOne q7 q24 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl))) _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.marked q7 q24 _ _ _
         (@Tropic.spot_intro q7 q24 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26))) _ (@Tropic.Mag.weak q7 q24 _ q34 _ _ q41 _ _ (@Tropic.spot_intro q7 q24 8 _ 15 rfl rfl) (@Tropic.Step.cost_lb q7 _)
         (Tropic.Step.cmp_z _ _ _ _ q10) q36))
       have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q42 (@Tropic.checked q7 q24 _ 15 rfl rfl)
       have q45 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q5 q12 _ q39
         (@Tropic.checked q7 q24 _ 15 rfl rfl) :); have q44 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q40) q43 :); (Tropic.Mag.finish _ _ q44 :)
       have q46 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q45)
       have q47 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q46
       have q49 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q16 _ (@Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q4 _
         (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q15)))
       have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Op.subRow q7 q11 q19)
       have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzPlus q7 q24 _ (@Tropic.Lin.rscale q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
         (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
       have q56 := fun (q54 : ¬Tropic.Good q7 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q54)
       have q57 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (Classical.byContradiction q56)
       have q58 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q57 2
       have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q53) _ q58
       have q63 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G))
       have q64 := Tropic.Mag.weak _ _ _ _ _ _ q25 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q63)
       have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q25 q14 q12 _ q64 q29
       have q67 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl)
       have q68 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q67)
       have q71 := fun (q69 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q69)
       have q76 := fun (q66 : Tropic.Cmp q7 q34 q18 q8) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q66 q71 (Tropic.Mag.twoMark q7 q4) :);
         have q73 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q68 _ q72) (@Tropic.checked q7 q24 _ 15 rfl rfl) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _
         (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q73 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q74
         (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :)
       have q77 := Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.cost_ub _ _ q76) q71
       have q78 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q77 (@Tropic.Mag.leftMark q7 _ _ _ q63)
       have q81 := fun (q62 : ¬Tropic.Cmp q7 (Scale.v G) q11 q8) => have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q62 q12 _ q78
         (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q79) :)
       have q82 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q81)
       have q83 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q23) (@Iff.refl _) q82
       have q85 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.rscale q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2))) _
         (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl)
         (@Tropic.Op.subRow q7 _ q11)))
       have q90 := fun (q86 : Tropic.Cmp q7 q34 q11 q8) => have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ (@Tropic.Mag.plus q7 q24 q4 _ q68 _ (@Tropic.Mag.plus q7 q24 q4 _
         (@Tropic.Mag.weak q7 q24 q4 q34 q18 _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q71 (Tropic.Mag.twoMark q7 q4)) _
         (@Tropic.Mag.weak q7 q24 q4 q34 q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q86 q77 (Tropic.Mag.twoMark q7 q4)))) (@Tropic.checked q7 q24 _ 15 rfl rfl) :);
         have q88 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q87 :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q88 (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :)
       have q91 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q90
       have q92 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q91 2
       have q97 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q24 _ (@Tropic.Lin.rscale q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
         (@Tropic.Lin.radd q7 q24 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 16 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
       have q99 := @Iff.mp _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 2 q11) (Scale.two_le (QS 509000000))
       have q100 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q99
       have q103 := fun (q96 : ¬Tropic.Promo q7 true q8 q11) => have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q96 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 15 12))) q98 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q100 :); (Tropic.Lin.finish q7 q24 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q101) 1
                                                                                                 (@Tropic.checked q7 q24 _ 15 rfl rfl) (Tropic.Step.pos_one q7) :)
       have q104 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q103)
       have q106 := fun (q84 : ¬Tropic.Cmp q7 q34 q11 q21) => have q93 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q84 :); have q94 := (Tropic.Lin.plus _ _ _ _ _ q92 (Tropic.Pack.spot
         (Nat.pow 15 13)) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q85) _ q94 :);
         (Tropic.Lin.finish q7 q24 true q11 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
            (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 13)))) q95 0
            (@Tropic.checked q7 q24 _ 15 rfl rfl) q104 :)
       have q107 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q77
       have q109 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q67)
       have q110 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl)
       have q111 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) (Tropic.Step.cost_ub _ _ q76) q71 (Tropic.Mag.twoMark q7 (Scale.v G))
       have q115 := fun (q61 : Tropic.Promo q7 true q21 q23) => have q108 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) q107 :); have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q7 q24 _ _
         (@Tropic.Mag.weak q7 q24 _ q34 q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) (Classical.byContradiction q106) q77 (Tropic.Mag.twoMark q7 (Scale.v G))) _
         (@Tropic.Mag.weak q7 q24 _ q34 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q23 _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) q107 (Tropic.Mag.twoMark q7 (Scale.v G)))) :);
         have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) _ q112 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) _ _
         (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q83 q108 _ q113 (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :)
       have q116 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 15 q23 15 rfl rfl) q115
       have q120 := fun (q118 : Tropic.Good q7 true false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q77 (Tropic.Step.sign_zero _ _ q118 q99)
       have q122 := fun (q51 : ¬Tropic.Promo q7 true q21 q19) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) q51 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 15 11))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q116 :); (Tropic.Lin.finish q7 q24 true q21 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                 (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))))
                                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q117) 0 (@Tropic.checked q7 q24 _ 15 rfl rfl) q120 :)
       have q123 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122)
       have q124 := Tropic.spot_intro q7 q24 10 (Tropic.Step.cost q7 q19) 15 rfl rfl
       have q125 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q4 q19)
       have q126 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) _ _ q124 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_link _ q34 _ _ q123 q107) q125
       have q127 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q24 _ q19 _ (@Tropic.spot_intro q7 q24 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ q4 q19 (@Tropic.Mag.rootMark q7 _))) _ q126
       have q128 := Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q18 _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl)
         (Tropic.Step.cost_ub _ _ q76) q71 q125) _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q11 _ (Tropic.spot_intro q7 q24 12 q11 15 rfl rfl) q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl)
         (Classical.byContradiction q106) q77 q125) _ (@Tropic.Mag.weak q7 q24 _ q34 q21 _ (Tropic.spot_intro q7 q24 13 q21 15 rfl rfl) q19 _ (Tropic.spot_intro q7 q24 11 q19 15 rfl rfl) q123 q107 q125)))
       have q129 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 9 q18 15 rfl rfl) _ q128 (@Tropic.checked q7 q24 _ 15 rfl rfl)
       have q130 := Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q129
       have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ q41 q10 q12 _ q130 (@Tropic.checked q7 q24 _ 15 rfl rfl)
       have q133 := @Spot.Wind _ qi1 _ _ _ qi2 qi3 qi4 _ pos _ _ _ _ b s
       have q134 := @Wind_beam _ qi1 κ C (room Ω pos) d (ipair live i) s
       have q135 := @pull_mild _ _ _ _ qi2 qi3 qi4 _ pos _ _ (Bay.Cal.mild (Bay.Beam.fst q134)) a
       have q136 := Bay.Cal.mild (@cal _ qi1 _ _ _ qi2 qi3 qi4 _ pos _ _ _ h)
       have q137 := Ray.Near.pair q133 y q135 (@pull_mild _ _ _ _ qi2 qi3 qi4 _ pos _ _ q136 a)
       have q139 := fun (q132 : Tropic.Cmp q7 q19 q8 q22) => Iff.mp (@Iff.refl _) q137 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q132)
       have q144 := Tropic.Mag.ofUnit _ _ q34 _ (Tropic.Mag.negUnit _ _ _ q67)
       have q147 := fun (q145 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q145)
       have q156 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q12
       have q159 := fun (q154 : Tropic.Promo q7 true q4 q16) => have q155 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q154) q33 :); have q157 := (Tropic.Mag.weak _ _ _ q34 _ _
         (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q154) q33 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q47 q155 _ (Tropic.Mag.plus _ _ _ _ q156 _ q157) (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q158 :)
       have q160 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q159
       have q164 := fun (q152 : ¬Tropic.Promo q7 true q4 q15) => have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q152 :); have q161 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 15 3))) q153 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q160 :); have q162 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ q4 _ (@Tropic.Lin.radd q7 q24 q16 _
         (@Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q15))) _ q161 :);
         (Tropic.Lin.finish q7 q24 true q4 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
            (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q162 0
            (@Tropic.checked q7 q24 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _))) :)
       have q165 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q164)
       have q166 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_link _ q34 _ _ q165 q33)
         (Tropic.Mag.rootMark q7 q34)
       have q167 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q165 q33 (Tropic.Mag.rootMark q7 q34)
       have q169 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q4 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
       have q170 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
       have q172 := fun (q143 : Tropic.Cmp q7 q34 q17 q8) => have q148 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q143 q147 (Tropic.Mag.rootMark q7 q34) :);
         have q149 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q144 _ q148) (@Tropic.checked q7 q24 _ 15 rfl rfl) :); have q150 := (Tropic.Mag.marked _ _ _ _ _
         (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) q149 :); have q151 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q34 _ q67) _ q150 :); have q168 := (Tropic.Mag.plus _ _ _ _ q151 _ (Tropic.Mag.plus _ _ _ _ q166 _ q167) :);
         have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q169 q12 _ q168 q170 :); (Tropic.Mag.finish _ _ q171 :)
       have q173 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) (Tropic.Step.cost_ub _ _ q172) q147 q125
       have q174 := Tropic.Mag.plus _ _ _ _ q173 _ (@Tropic.Mag.marked q7 q24 _ q4 _ q35 (@Tropic.Mag.leftMark q7 _ q4 q19 (@Tropic.Mag.rootMark q7 _)))
       have q184 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q164)
       have q190 := fun (q1 : ¬AlmostEq (jGoal G) q2 q3) => have q141 := (fun (q140 : ¬Grow (jGoal G) 1 (q2 - q3)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q140) :); have q142 := (@Iff.mp _ (Tropic.Cmp q7 q15 q8 q22) (@RTrop.grow G _ _ _)
         (Classical.byContradiction q141) :); have q180 := (fun (q50 : Tropic.Cmp q7 q34 q15 q4) => have q175 := (Tropic.Mag.plus _ _ _ _ q174 _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q4 _
         (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q7 q4) q33 q125) _ (@Tropic.Mag.weak q7 q24 _ q34 q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q50
         (Tropic.Step.cmp_link _ q34 _ _ q165 q33) q125)) :); have q176 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) _ q175 (@Tropic.checked q7 q24 _ 15 rfl rfl) :);
         have q177 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 14 q22 15 rfl rfl) q142 q12 q176 :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q7 q24 14 q22 15 rfl rfl) _ _ (Tropic.spot_intro q7 q24 1 q8 15 rfl rfl) q139 (Tropic.Step.cmp_link _ _ _ _ q142 q12) _ q177 (@Tropic.checked q7 q24 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _
         (Tropic.Mag.joinOut _ _ _ _ q131 q178) :) :); have q181 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q24 5 q4 15 rfl rfl) q180 :); have q186 := (fun (q48 : ¬Tropic.Promo q7 false q15 q16) =>
         have q182 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q48 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q181 (Tropic.Pack.spot
         (Nat.pow 15 0)) q182 :); (Tropic.Lin.finish q7 q24 true q15 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0))))
         (Tropic.Lin.plus _ _ _ _ _ q49 _ q183) 0 (@Tropic.checked q7 q24 _ 15 rfl rfl) q184 :) :); have q187 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q186) :); have q188 := (Tropic.Step.cmp_link _ q34 _ _ q187
         (Tropic.Step.cmp_link _ q34 _ _ q165 q33) :); have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q47 q188 _ (@Tropic.Mag.plus q7 q24 _ _
         (@Tropic.Mag.plus q7 q24 _ _ q109 _ (@Tropic.Mag.scaleLB q7 q24 _ q15 _ (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl))) _ (@Tropic.Mag.plus q7 q24 _ _ (@Tropic.Mag.weak q7 q24 _ q34 q17 _
         (Tropic.spot_intro q7 q24 2 q17 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) (Tropic.Step.cost_ub _ _ q172) q147 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q24 _ q34 q15 _
         (Tropic.spot_intro q7 q24 3 q15 15 rfl rfl) q16 _ (Tropic.spot_intro q7 q24 0 q16 15 rfl rfl) q187 (Tropic.Step.cmp_link _ q34 _ _ q165 q33) (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q24 _ 15 rfl rfl) :);
         (Tropic.Mag.finish _ _ q189 :)
       exact Classical.byContradiction q190)
    · exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_pair J) (Plot.app (Plot.app (legal_Wind d J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
        ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) live) J) ‹Plot x›))) (legal_auto s J)))
        (legal_auto Z J)
    · intro k; (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 qi3 qi4
                let q2 := Wind d (ipair live k) s
                let q3 := Ray.pair q2 Z
                have q5 := @Scale.instIsStrictOrderedRingR G
                let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                let q7 := Tropic.Step.one q6
                have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                let q10 := Scale.res G (Q 505000000)
                let q11 := q3 ^ 2
                let q12 := Ray.energy q2
                let q13 := q12 * Ray.energy Z
                let q14 := Tropic.Op.sub q6 q11 q13
                let q15 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => q11)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q12) fun h => Ray.energy Z)
                  (Tropic.fork q6 5 (fun h => q13) fun h => q14)) }
                have q18 := Tropic.spot_intro q6 q15 4 (Ray.energy Z) 17 rfl rfl
                have q21 := @Iff.mp _ (Tropic.Good q6 true true q14) (Tropic.Op.leSub q6 q11 q13) (@Ray.cs G κ C (room Ω pos) q2 Z)
                have q22 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q15 6 q14 17 rfl rfl) q21
                have q49 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))))) 17 rfl rfl
                have q51 := fun (q1 : ¬Grow (jGoal G) q3 1) => have q16 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q15 1 q3 17 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q11 17 rfl rfl) _ (@Eq.refl (Scale.R G) q11)
                  (Tropic.Step.cmp_z q6 q10 q3 q7 q1) :); have q17 := (Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q16) :); have q27 := (fun (q25 : Tropic.Good q6 true true q11) => Tropic.Step.cmp_z q6 q10 q3 q7 q1 (@Iff.mp _ _
                  (@Tropic.Step.pow_zero_link q6 q3 q11 1 (@Eq.refl (Scale.R G) q11)) (@Tropic.Step.sign_zero q6 q11 (@Tropic.Step.pow_even q6 q3 q11 1 (@Eq.refl (Scale.R G) q11)) q25)) :); have q29 := (fun (q19 : ¬Tropic.Cmp q6
                  (Tropic.Step.two q6) q11 q13) => have q20 := (Tropic.Lin.ofSmall q6 q15 true q11 true q13 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q6 q15 5 q13 17 rfl rfl) q19 :); have q23 := (Tropic.Lin.plus _ _ _ _
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q22 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ q11 _ (@Tropic.Lin.radd q6 q15 q14 _
                  (@Tropic.spot_intro q6 q15 6 q14 17 rfl rfl) q13 _ (Tropic.spot_intro q6 q15 5 q13 17 rfl rfl) q11 _ (Tropic.spot_intro q6 q15 2 q11 17 rfl rfl) (@Tropic.Op.subRow q6 q11 q13))) _ q23 :);
                  (Tropic.Lin.finish q6 q15 true q11 true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q6 q15 2 q11 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
                  (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q24 0
                  (@Tropic.checked q6 q15 _ 17 rfl rfl) q27 :) :); have q32 := (fun (q30 : Tropic.Good q6 false false q11) => Tropic.Step.cmp_z q6 q10 q3 q7 q1 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q3 q11 1 (@Eq.refl
                  (Scale.R G) q11)) q30) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32 :); have q34 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q15 3 q12 17 rfl rfl) _ _ q18 _ _
                  (Tropic.spot_intro q6 q15 5 q13 17 rfl rfl) (@Eq.refl (Scale.R G) q13) q33 :); have q35 := (Tropic.Mag.ofUnit _ _ q10 _ q34 :); have q36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q6 _ _ _ q7 _
                  (@Tropic.spot_intro q6 _ 0 q7 17 rfl rfl) q3 _ (@Tropic.spot_intro q6 _ 1 q3 17 rfl rfl) q1 q9) _ (Tropic.Mag.plus _ _ _ _ q17 _ q35) :); have q40 := (fun (q37 : Tropic.Good q6 false false q12) =>
                  have q38 := (Tropic.Step.prod_left q6 q12 (Ray.energy Z) q13 rfl q37 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32 q38 :) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q6 q15 3 q12 17 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q7 17 rfl rfl) (@Late.W_j _ qi1 _ _ _ _ _ l (ipair live k) s) q40 (Tropic.Mag.rootMark q6 q10) :); have q45 := (fun
                  (q42 : Tropic.Good q6 false false (Ray.energy Z)) => have q43 := (Tropic.Step.prod_right q6 q12 (Ray.energy Z) q13 rfl q42 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32 q43 :) :);
                  have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q6 q15 0 q7 17 rfl rfl) z q45 (Tropic.Mag.rootMark q6 q10) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 q11 17 rfl rfl) _ _
                  (Tropic.spot_intro q6 q15 5 q13 17 rfl rfl) (Classical.byContradiction q29) q32 (Tropic.Mag.twoMark q6 q10) :); have q48 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q46 _ q47) :);
                  have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q7 17 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q3 17 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q36 _ q48) q49 :); (Tropic.Mag.finish _ _ q50 :)
                exact Classical.byContradiction q51)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := Ray.pair (Wind d (ipair live i) s) Z
   let q3 := Ray.pair (Vane d live s) Z
   let q4 := Q 505000000
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q9 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
   have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Q 509000000) q8) (@Iff.refl _) (Q_gap q9)
   let q11 := Scale.v polish
   have q12 := Tropic.Step.cmp_link q7 q11 (Q 509000000) q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
   have q13 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q14 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509000000) (Q 510000000) q8) (@Iff.refl _) (Q_gap q13)
   let q15 := Scale.R.val (Scale.res G q4)
   let q16 := q4 - q15
   let q17 := Tropic.Step.cost q7 q15
   let q18 := Tropic.Step.cost q7 q11
   let q19 := Scale.R.val (Scale.res G q11)
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q21 := Tropic.Op.sub q7 2 q11
   have q22 := instHFiniteHFin N
   let q23 := Scale.R.val (ravg fun i => Ray.pair (Wind d (ipair live i) s) Z)
   let q24 := Scale.R.val q3 - q23
   let q25 := Scale.R.val q2 - Scale.R.val q3
   let q26 := q11 - q19
   let q27 := Scale.R.val q2 - q23
   let q28 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q8) (Tropic.fork q7 2 (fun h => q17) (Tropic.fork q7 3 (fun h => q15) fun h =>
                                      Q 510000000))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q4) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q4) fun h => Q 509000000)) (Tropic.fork q7 8 (fun h => Tropic.Step.cost q7 (Q 509000000))
                                      (Tropic.fork q7 9 (fun h => q18) fun h => Tropic.Step.cost q7 q19)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q19) fun h => q11) (Tropic.fork q7 13 (fun h => q21)
     (Tropic.fork q7 14 (fun h => q24) fun h => q25))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h => q26) (Tropic.fork q7 17 (fun h => 2) fun h => Scale.R.val q3)) (Tropic.fork q7 19 (fun h => Scale.R.val q2) (Tropic.fork q7 20 (fun h =>
     q27) fun h => q23)))) }
   have q29 := Tropic.spot_intro q7 q28 4 (Q 510000000) 15 rfl rfl
   have q30 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
   have q31 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
   have q32 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) q31
   have q33 := Tropic.checked q7 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
   have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q29 q14 q12 _ q32 q33
   have q37 := fun (q35 : Tropic.Good q7 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q7 true true q4) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q4 true q35)
   let q38 := Tropic.Step.two q7
   have q39 := Tropic.spot_intro q7 q28 6 (Tropic.Step.cost q7 q4) 15 rfl rfl
   have q40 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G)) q4)
   have q41 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q7 q4) q37 q40
   have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q28 _ q4 _ (@Tropic.spot_intro q7 q28 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q4 q30)) _ q41
   have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q28 _ _ (@Tropic.Mag.ofOne q7 q28 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl))) _ q42
   have q45 := Tropic.spot_intro q7 q28 7 (Q 509000000) 15 rfl rfl
   have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q28 _ _ (@Tropic.Mag.ofOne q7 q28 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl))) _ (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.marked q7 q28 _ _ _
     (@Tropic.spot_intro q7 q28 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30))) _ (@Tropic.Mag.weak q7 q28 _ q38 _ _ q45 _ _ (@Tropic.spot_intro q7 q28 8 _ 15 rfl rfl) (@Tropic.Step.cost_lb q7 _)
     (Tropic.Step.cmp_z _ _ _ _ q10) q40))
   have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q45 q10 q12 _ q46 (@Tropic.checked q7 q28 _ 15 rfl rfl)
   have q49 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q4 q8) => have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) q5 q12 _ q43
     (@Tropic.checked q7 q28 _ 15 rfl rfl) :); have q48 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q44) q47 :); (Tropic.Mag.finish _ _ q48 :)
   have q50 := Tropic.Op.impApp _ _ (@Scale.res_approx G q4) (Classical.byContradiction q49)
   have q51 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q16) (@Iff.refl _) q50
   have q53 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.radd q7 q28 q16 _ (@Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q4 _
     (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q15)))
   have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q28 16 q26 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 11 q19 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) (Tropic.Op.subRow q7 q11 q19)
   have q57 := Tropic.Lin.rzPlus _ _ _ q56 _ (@Tropic.Lin.rzPlus q7 q28 _ (@Tropic.Lin.rscale q7 q28 _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
     (@Tropic.Lin.radd q7 q28 q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
   have q60 := fun (q58 : ¬Tropic.Good q7 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q58)
   have q61 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (Classical.byContradiction q60)
   have q62 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q61 2
   have q63 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q57) _ q62
   have q67 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Q 509000000) (Scale.v G))
   have q68 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q67)
   have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q29 q14 q12 _ q68 q33
   have q71 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q7 q28 _ (@Tropic.Lin.rscale q7 q28 _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
     (@Tropic.Lin.radd q7 q28 q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
   have q73 := @Iff.mp _ (Tropic.Good q7 true true q21) (Tropic.Op.leSub q7 2 q11) (Scale.two_le (QS 509000000))
   have q74 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q73
   have q77 := fun (q70 : ¬Tropic.Promo q7 true q8 q11) => have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) q70 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 12))) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q74 :); (Tropic.Lin.finish q7 q28 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q75) 1 (@Tropic.checked q7 q28 _ 15 rfl rfl) (Tropic.Step.pos_one q7) :)
   have q78 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77)
   have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q38 _ _ q78 q12) (@Tropic.Mag.leftMark q7 _ _ _ q67)
   have q82 := fun (q66 : ¬Tropic.Cmp q7 (Scale.v G) q11 q8) => have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) q66 q12 _ q79
     (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q80) :)
   have q83 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q82)
   have q84 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q26) (@Iff.refl _) q83
   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.rscale q7 q28 _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2))) _
     (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.radd q7 q28 q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 17 _ 15 rfl rfl) (@Tropic.Op.subRow q7 _ q11)))
   have q88 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl)
   have q89 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q88)
   have q93 := fun (q91 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q91)
   have q98 := fun (q90 : Tropic.Cmp q7 q38 q18 q8) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q90 q93 (Tropic.Mag.twoMark q7 q4) :);
     have q95 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q89 _ q94) (@Tropic.checked q7 q28 _ 15 rfl rfl) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _
     (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q45 q10 q12 _ q96
     (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q97 :)
   have q99 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) (Tropic.Step.cost_ub _ _ q98) q93 (Tropic.Mag.twoMark q7 q4)
   have q105 := fun (q87 : Tropic.Cmp q7 q38 q11 q8) => have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q87 (Tropic.Step.cmp_link _ q38 _ _ q78 q12)
     (Tropic.Mag.twoMark q7 q4) :); have q101 := (Tropic.Mag.plus _ _ _ _ q89 _ (Tropic.Mag.plus _ _ _ _ q99 _ q100) :); have q102 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ q101
     (@Tropic.checked q7 q28 _ 15 rfl rfl) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q102 :);
     have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q45 q10 q12 _ q103 (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
   have q106 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q105
   have q107 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q106 2
   have q111 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q77)
   have q113 := fun (q85 : ¬Tropic.Cmp q7 q38 q11 q21) => have q108 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q85 :); have q109 := (Tropic.Lin.plus _ _ _ _ _ q107 (Tropic.Pack.spot
     (Nat.pow 15 13)) q108 :); have q110 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q86) _ q109 :);
     (Tropic.Lin.finish q7 q28 true q11 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 15 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 13)))) q110 0
        (@Tropic.checked q7 q28 _ 15 rfl rfl) q111 :)
   have q114 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) (Tropic.Step.cmp_link _ q38 _ _ q78 q12)
   have q116 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q88)
   have q117 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl)
   have q118 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) (Tropic.Step.cost_ub _ _ q98) q93 (Tropic.Mag.twoMark q7 (Scale.v G))
   have q122 := fun (q65 : Tropic.Promo q7 true q21 q26) => have q115 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q65) q114 :); have q119 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.plus q7 q28 _ _
     (@Tropic.Mag.weak q7 q28 _ q38 q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) (Classical.byContradiction q113) (Tropic.Step.cmp_link _ q38 _ _ q78 q12) (Tropic.Mag.twoMark q7
     (Scale.v G))) _ (@Tropic.Mag.weak q7 q28 _ q38 q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q26 _ (Tropic.spot_intro q7 q28 16 q26 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q65) q114 (Tropic.Mag.twoMark q7 (Scale.v G)))) :);
     have q120 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q116 _ q117) _ q119 :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 16 q26 15 rfl rfl) _ _
     (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q84 q115 _ q120 (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :)
   have q123 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 16 q26 15 rfl rfl) q122
   have q127 := fun (q125 : Tropic.Good q7 true false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) (Tropic.Step.cmp_link _ q38 _ _ q78 q12) (Tropic.Step.sign_zero _ _ q125 q73)
   have q129 := fun (q55 : ¬Tropic.Promo q7 true q21 q19) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 11 q19 15 rfl rfl) q55 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 11))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))) q123 :); (Tropic.Lin.finish q7 q28 true q21 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 17)) 1)
                                                                                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
                                                                                             (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q63 _ q124) 0 (@Tropic.checked q7 q28 _ 15 rfl rfl) q127 :)
   have q130 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129)
   have q131 := Tropic.spot_intro q7 q28 10 (Tropic.Step.cost q7 q19) 15 rfl rfl
   have q132 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q4 q19)
   have q133 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 11 q19 15 rfl rfl) _ _ q131 (Tropic.Step.cost_lb q7 q19) (Tropic.Step.cmp_link _ q38 _ _ q130 q114) q132
   have q134 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q28 _ q19 _ (@Tropic.spot_intro q7 q28 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 _ q4 q19 (@Tropic.Mag.rootMark q7 _))) _ q133
   have q135 := Tropic.Mag.plus _ _ _ _ q134 _ (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.weak q7 q28 _ q38 q18 _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q98) q93 q132) _ (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.weak q7 q28 _ q38 q11 _ (Tropic.spot_intro q7 q28 12 q11 15 rfl rfl) q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl)
     (Classical.byContradiction q113) (Tropic.Step.cmp_link _ q38 _ _ q78 q12) q132) _ (@Tropic.Mag.weak q7 q28 _ q38 q21 _ (Tropic.spot_intro q7 q28 13 q21 15 rfl rfl) q19 _ (Tropic.spot_intro q7 q28 11 q19 15 rfl rfl) q130 q114 q132)))
   have q136 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q28 9 q18 15 rfl rfl) _ q135 (@Tropic.checked q7 q28 _ 15 rfl rfl)
   have q137 := Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q136
   have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ q45 q10 q12 _ q137 (@Tropic.checked q7 q28 _ 15 rfl rfl)
   have q140 := @Plays.V_pair _ qi1 _ _ _ _ _ (@Late.plays _ qi1 _ _ _ _ _ l) live s (@cal _ qi1 _ _ _ qi2 qi3 qi4 _ pos _ _ _ h)
   have q142 := fun (q139 : Tropic.Cmp q7 q19 q8 q24) => Iff.mp (@Iff.refl _) q140 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q139)
   have q144 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q28 q27 _ (@Tropic.spot_intro q7 q28 20 q27 15 rfl rfl) q23 _ (@Tropic.spot_intro q7 q28 21 q23 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 19 _ 15 rfl rfl)
     (@Tropic.Op.subRow q7 _ q23)) _ (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.radd q7 q28 q24 _ (Tropic.spot_intro q7 q28 14 q24 15 rfl rfl) q23 _ (@Tropic.spot_intro q7 q28 21 q23 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 18 _ 15 rfl rfl)
     (@Tropic.Op.subRow q7 _ q23)))
   have q145 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q28 _ (@Tropic.Lin.radd q7 q28 q25 _ (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 18 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q28 19 _ 15 rfl rfl)
     (@Tropic.Op.subRow q7 _ _))) _ q144
   have q149 := fun (q147 : Tropic.Cmp q7 q15 q8 q27) => Iff.mp (@Iff.refl _) eq (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q147)
   have q164 := Tropic.Mag.ofUnit _ _ q38 _ (Tropic.Mag.negUnit _ _ _ q88)
   have q167 := fun (q165 : Tropic.Good q7 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q165)
   have q176 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q12
   have q179 := fun (q174 : Tropic.Promo q7 true q4 q16) => have q175 := (Tropic.Step.cmp_link _ q38 _ _ (Tropic.Step.promo_cmp _ _ _ _ q174) q37 :); have q177 := (Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) _ _
     (Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q174) q37 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) _ _
     (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q51 q175 _ (Tropic.Mag.plus _ _ _ _ q176 _ q177) (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q178 :)
   have q180 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) q179
   have q184 := fun (q172 : ¬Tropic.Promo q7 true q4 q15) => have q173 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q172 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 3))) q173 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q180 :); have q182 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q28 _ q4 _ (@Tropic.Lin.radd q7 q28 q16 _
     (@Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) (@Tropic.Op.subRow q7 q4 q15))) _ q181 :);
     (Tropic.Lin.finish q7 q28 true q4 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
        (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q182 0
        (@Tropic.checked q7 q28 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q4) (@And.left _ _ (@Q_large _))) :)
   have q185 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q184)
   have q186 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_link _ q38 _ _ q185 q37) (Tropic.Mag.rootMark q7 q38)
   have q187 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q185 q37 (Tropic.Mag.rootMark q7 q38)
   have q189 := @Iff.mp _ (¬Tropic.Cmp q7 q38 q4 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q190 := Tropic.checked q7 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
   have q192 := fun (q163 : Tropic.Cmp q7 q38 q17 q8) => have q168 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q163 q167 (Tropic.Mag.rootMark q7 q38) :);
     have q169 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q164 _ q168) (@Tropic.checked q7 q28 _ 15 rfl rfl) :); have q170 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) q169 :); have q171 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q88) _ q170 :); have q188 := (Tropic.Mag.plus _ _ _ _ q171 _ (Tropic.Mag.plus _ _ _ _ q186 _ q187) :);
     have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) q189 q12 _ q188 q190 :); (Tropic.Mag.finish _ _ q191 :)
   have q193 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) (Tropic.Step.cost_ub _ _ q192) q167 q132
   have q194 := Tropic.Mag.plus _ _ _ _ q193 _ (@Tropic.Mag.marked q7 q28 _ q4 _ q39 (@Tropic.Mag.leftMark q7 _ q4 q19 (@Tropic.Mag.rootMark q7 _)))
   have q205 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q184)
   have q211 := fun (q1 : ¬AlmostEq (jGoal G) q2 q3) => have q151 := (fun (q150 : ¬Grow (jGoal G) 1 (q2 - q3)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q150) :); have q152 := (@Iff.mp _ (Tropic.Cmp q7 q15 q8 q25) (@RTrop.grow G _ _ _)
     (Classical.byContradiction q151) :); have q155 := (fun (q146 : Tropic.Cmp q7 q38 q25 q27) => have q153 := (Tropic.Step.cmp_link _ _ _ _ q146 (Tropic.Step.cmp_link _ _ _ _ q152 q12) :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q28 20 q27 15 rfl rfl) _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q149 q153 _ (@Tropic.Mag.plus q7 q28 q15 _ (@Tropic.Mag.weak q7 q28 q15 q15 q8 _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q25 _
     (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) q152 q12 (@Tropic.Mag.rootMark q7 q15)) _ (@Tropic.Mag.weak q7 q28 q15 q38 q25 _ (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) q27 _ (Tropic.spot_intro q7 q28 20 q27 15 rfl rfl) q146
     (Tropic.Step.cmp_link _ _ _ _ q152 q12) (@Tropic.Mag.twoMark q7 q15))) (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q154 :) :); have q156 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q28 20 q27 15 rfl rfl) q155 :); have q161 := (fun (q143 : ¬Tropic.Cmp q7 q38 q25 q24) => have q157 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q28 14 q24 15 rfl rfl) q143 :);
     have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))) q156 (Tropic.Pack.spot (Nat.pow 15 14)) q157 :); have q159 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q25 _ q145) _ q158 :);
     (Tropic.Lin.finish q7 q28 false q25 true (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Pack.spot (Nat.pow 15 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 18))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))) (Tropic.Pack.spot (Nat.pow 15 14)))) q159 0 (@Tropic.checked q7 q28 _ 15 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q152 q12) :) :);
     have q162 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q161) (Tropic.Step.cmp_link _ _ _ _ q152 q12) :); have q201 := (fun (q54 : Tropic.Cmp q7 q38 q15 q4) => have q195 := (Tropic.Mag.plus _ _ _ _ q194 _
     (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.weak q7 q28 _ q38 q4 _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q7 q4) q37 q132) _ (@Tropic.Mag.weak q7 q28 _ q38 q15 _
     (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q4 _ (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) q54 (Tropic.Step.cmp_link _ q38 _ _ q185 q37) q132)) :); have q196 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) _ q195 (@Tropic.checked q7 q28 _ 15 rfl rfl) :); have q197 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) _ _
     (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) q152 q12 q196 :); have q198 := (Tropic.Mag.plus _ _ _ _ q197 _ (@Tropic.Mag.weak q7 q28 _ q38 q25 _ (Tropic.spot_intro q7 q28 15 q25 15 rfl rfl) q24 _
     (Tropic.spot_intro q7 q28 14 q24 15 rfl rfl) (Classical.byContradiction q161) (Tropic.Step.cmp_link _ _ _ _ q152 q12) q132) :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q28 14 q24 15 rfl rfl) _ _
     (Tropic.spot_intro q7 q28 1 q8 15 rfl rfl) q142 q162 _ q198 (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q199) :) :); have q202 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q28 5 q4 15 rfl rfl) q201 :); have q207 := (fun (q52 : ¬Tropic.Promo q7 false q15 q16) => have q203 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) q52 :);
     have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q202 (Tropic.Pack.spot (Nat.pow 15 0)) q203 :); (Tropic.Lin.finish q7 q28 true q15 true (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q204) 0 (@Tropic.checked q7 q28 _ 15 rfl rfl) q205 :) :);
     have q208 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q207) :); have q209 := (Tropic.Step.cmp_link _ q38 _ _ q208 (Tropic.Step.cmp_link _ q38 _ _ q185 q37) :); have q210 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q51 q209 _ (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.plus q7 q28 _ _ q116 _ (@Tropic.Mag.scaleLB q7 q28 _ q15 _
     (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl))) _ (@Tropic.Mag.plus q7 q28 _ _ (@Tropic.Mag.weak q7 q28 _ q38 q17 _ (Tropic.spot_intro q7 q28 2 q17 15 rfl rfl) q15 _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl)
     (Tropic.Step.cost_ub _ _ q192) q167 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q28 _ q38 q15 _ (Tropic.spot_intro q7 q28 3 q15 15 rfl rfl) q16 _ (Tropic.spot_intro q7 q28 0 q16 15 rfl rfl) q208
     (Tropic.Step.cmp_link _ q38 _ _ q185 q37) (Tropic.Mag.twoMark q7 (Scale.v G))))) (@Tropic.checked q7 q28 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q210 :)
   exact Classical.byContradiction q211)

/-- First moment prediction: zero through J. -/
theorem Predict.first (h : d.Predict i Z) (l : d.Late f)
    (n : (hval i : ℝˢ) ≼ₐ[Q 505000000] 1)
    (z : Z.Mild (jGoal G)) (s) :
    (d.X (ipair live i) s).pair Z =ₐ[jGoal G] 0 := by
  have e := (l.mean s).pair_l z
  rw [Ray.zero_pair] at e; (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 qi2 qi3 qi4
                            let q2 := Ray.pair (X d (ipair live i) s) Z
                            have q4 := @Scale.instIsStrictOrderedRingR G
                            let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                            let q6 := Tropic.Step.two q5
                            let q7 := q2 - 0
                            let q8 := Ray.pair (M d live s) Z
                            let q9 := q2 - q8
                            let q10 := Tropic.Step.zero q5
                            let q11 := Tropic.Step.one q5
                            let q12 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q11) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q10) fun h => q2)
                              (Tropic.fork q5 5 (fun h => q8 - 0) fun h => q8)) }
                            have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 5 (q8 - 0) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q10 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 q8 13 rfl rfl) (Tropic.Op.subRow q5 q8 q10)
                            have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 q8 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q2 13 rfl rfl) (Tropic.Op.subRow q5 q2 q8)
                            have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.rzNeg _ _ _ q14)
                            have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ q7 _ (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 4 q2 13 rfl rfl)
                              (@Tropic.Op.subRow q5 q2 _)) _ q15
                            let q19 := Scale.res G (Q 505000000)
                            have q21 := @avgX _ qi1 _ _ _ qi2 qi3 qi4 _ pos _ _ _ _ h l n z s
                            have q22 := @Iff.mp _ (¬Tropic.Cmp q5 q19 q11 q9) (@Iff.refl _) q21
                            have q29 := Tropic.Lin.ofZero _ _ false q7 _ q16
                            have q35 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                            have q37 := fun (q1 : ¬AlmostEq (jGoal G) q2 0) => have q20 := (fun (q18 : ¬Tropic.Cmp q5 q19 q11 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q22) :); have q25 := (fun (q17 : Tropic.Cmp q5 q6 q7 (q8 - 0)) => have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 5
                              (q8 - 0) 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q11 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (Tropic.Step.cmp_link _ _ _ _ q17 q23) _ (@Tropic.Mag.plus q5 q12 q19 _ (@Tropic.Mag.weak q5 q12 q19 q19 q11 _
                              (Tropic.spot_intro q5 q12 1 q11 13 rfl rfl) q7 _ (@Tropic.spot_intro q5 q12 2 q7 13 rfl rfl) (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.rootMark q5 q19)) _
                              (@Tropic.Mag.weak q5 q12 q19 q6 q7 _ (@Tropic.spot_intro q5 q12 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 5 (q8 - 0) 13 rfl rfl) q17 q23 (@Tropic.Mag.twoMark q5 q19)))
                              (@Tropic.checked q5 q12 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :) :); have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 5 (q8 - 0) 13 rfl rfl) q25 :); have q31 := (fun
                              (q3 : ¬Tropic.Cmp q5 q6 q7 q9) => have q27 := (Tropic.Lin.ofSmall q5 q12 false q7 false q9 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q5 q12 0 q9 13 rfl rfl) q3 :);
                              have q28 := (Tropic.Lin.plus q5 q12 false q7 (Tropic.Pack.spot (Nat.pow 13 5)) q26 (Tropic.Pack.spot (Nat.pow 13 0)) q27 :); (Tropic.Lin.finish q5 q12 false q7 false (Tropic.Pack.spot (Nat.pow 13 2))
                              (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 13 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q28) 0 (@Tropic.checked q5 q12 _ 13 rfl rfl) q23 :) :);
                              have q32 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q23 :); have q33 := (Tropic.Mag.weak q5 q12 q19 q19 q11 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q12 1 q11 13 rfl rfl) q7
                              (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q12 2 q7 13 rfl rfl) (Classical.byContradiction q20) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.rootMark q5 q19) :);
                              have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 0 q9 13 rfl rfl) (Classical.byContradiction q31) q23 (Tropic.Mag.twoMark q5 q19) :);
                              have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q11 13 rfl rfl) q22 q32 _ (Tropic.Mag.plus _ _ _ _ q33 _ q34) q35 :);
                              (Tropic.Mag.finish _ _ q36 :)
                            exact Classical.byContradiction q37)

/-- Response of clipped square (without sign). -/
def sqTap (d : Deck E) (u : Pairing) (s : Bit) (Y : E.Ray) :=
  G.res' (sign s) (by unfold sign; split <;> (first
                                              | (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1 _ _ _ _ _
                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                 let q4 := Tropic.Step.one q3
                                                 let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                 let q7 := Q 510000000
                                                 have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _))
                                                   (Tropic.Step.of_zero q3 q7 true q6)
                                                 have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
                                                 have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _
                                                   (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                                                 exact Classical.byContradiction q12)
                                              | (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1 _ _ _ _ _
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := Q 510000000
                                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                                   (Tropic.Step.of_zero q4 q5 true q2)
                                                 let q8 := Tropic.Step.one q4
                                                 have q9 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q8 (@tall _ qi1) q7
                                                 have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => -1) fun h => Tropic.Step.zero q4) }) 1 (-1) 7 rfl rfl
                                                 have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => -1) fun h => Tropic.Step.zero q4) }) 0 q8 7 rfl rfl
                                                 have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => -1) fun h => Tropic.Step.zero q4) }) 2 (Tropic.Step.zero q4) 7 rfl rfl
                                                 have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.negRow q4 q8)
                                                 have q15 := Tropic.Lin.ofZero q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => -1) fun h => Tropic.Step.zero q4) }) false (-1) (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Lin.rzNeg _ _ _ q14)
                                                 have q16 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                                 have q17 := Tropic.Lin.ofGood q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => -1) fun h => Tropic.Step.zero q4) }) false (-1) true (Tropic.Step.zero q4)
                                                   (Tropic.Pack.spot (Nat.pow 7 2)) q13 q16
                                                 have q22 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => -1) fun h => Tropic.Step.zero q4) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 7 1))))) 7 rfl rfl
                                                 have q24 := fun (q1 : ¬Scale.Mod G (-1)) => have q20 := (fun (q10 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) (-1) q8) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 7 2))) q17 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q10) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _
                                                   (Tropic.Lin.plus _ _ _ _ _ q15 _ q18) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v G) (-1) q8 q1) :) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12
                                                   (Classical.byContradiction q20) (Tropic.Step.cmp_z q4 (Scale.v G) (-1) q8 q1) (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                                   have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q11 q1 q9 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                 exact Classical.byContradiction q24))) * d.tap u s Y

set_option maxHeartbeats 4000000 in
/-- Second moment (clipped) prediction through accuracy:
use Vane as for avgX, linear correction negligible by first
(and tap flips between signs). -/
theorem Predict.second (h : d.Predict i Z) (l : d.Late f)
    (n : (hval i : ℝˢ) ≼ₐ[Q 505000000] 1)
    (p : Pale Z) (s) :
    d.sqTap (ipair live i) s Z =ₐ[aim G] G.res f.val * Z.tr := by
  have z : Z.Mild (jGoal G) := by (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 qi2 qi3
                                   have q3 := @Scale.instIsStrictOrderedRingR G
                                   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                   let q5 := Tropic.Step.one q4
                                   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                   let q9 := Ray.energy Z
                                   let q10 := Tropic.Op.sub q4 q9 (Ray.tr Z)
                                   let q11 := Tropic.Op.sub q4 (Ray.tr Z) q5
                                   let q12 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => q10) (Tropic.fork q4 3 (fun h => Ray.tr Z) fun h => q11)) }
                                   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 2 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 (Ray.tr Z) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q9 11 rfl rfl) (Tropic.Op.subRow q4 q9
                                     (Ray.tr Z))
                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q12 4 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 (Ray.tr Z) 11 rfl rfl) (Tropic.Op.subRow q4
                                     (Ray.tr Z) q5)
                                   have q15 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                   have q18 := @Iff.mp _ (Tropic.Good q4 true true q10) (Tropic.Op.leSub q4 q9 (Ray.tr Z)) (And.left (Pale.value p))
                                   have q19 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q12 2 q10 11 rfl rfl) q18
                                   have q20 := @Iff.mp (Ray.tr Z ≤ 1) (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 (Ray.tr Z) q5) (And.right (Pale.value p))
                                   have q21 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q12 4 q11 11 rfl rfl) q20
                                   have q22 := Tropic.Lin.plus q4 q12 true q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q21
                                   let q25 := Scale.res G (Q 505000000)
                                   have q30 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                   have q32 := fun (q1 : ¬Ray.Mild (jGoal G) Z) => have q26 := (fun (q23 : Tropic.Good q4 true true q9) => have q24 := (Tropic.Step.sign_zero q4 q9 (@Ray.energy_nonneg G κ C (room Ω pos) Z) q23 :);
                                     (Tropic.Step.cmp_z q4 q25 q9 q5 q1 q24 :) :); have q28 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q9 q5) => have q16 := (Tropic.Lin.ofSmall q4 q12 true q9 true q5 (Tropic.Pack.spot (Nat.pow 11 0))
                                     (Tropic.spot_intro q4 q12 0 q5 11 rfl rfl) q8 :); have q17 := (Tropic.Lin.plus q4 q12 true q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot
                                     (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 11 3))))) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q16 :); (Tropic.Lin.finish q4 q12 true q9 true (Tropic.Pack.spot (Nat.pow 11 1))
                                     (@Tropic.spot_intro q4 _ 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                     (Tropic.Lin.plus _ _ _ _ _ q17 _ q22) 0 (@Tropic.checked q4 q12 _ 11 rfl rfl) q26 :) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q9 11 rfl rfl) _ _
                                     (Tropic.spot_intro q4 q12 0 q5 11 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z q4 q25 q9 q5 q1) (Tropic.Mag.twoMark q4 q25) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q4 q12 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q9 11 rfl rfl) q1 q7 _ q29 q30 :); (Tropic.Mag.finish _ _ q31 :)
                                   exact Classical.byContradiction q32)
  have e := l.vane.pair_l (show Z.Mild (aim G) by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2 qi3
                                                   have q2 := @Scale.instIsStrictOrderedRingR G
                                                   let q3 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }
                                                   let q4 := Ray.energy Z
                                                   let q5 := Tropic.Step.one q3
                                                   let q9 := Tropic.Op.sub q3 q4 (Ray.tr Z)
                                                   let q10 := Tropic.Op.sub q3 (Ray.tr Z) q5
                                                   let q11 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => q4) (Tropic.fork q3 2 (fun h => q9) (Tropic.fork q3 3 (fun h => Ray.tr Z)
                                                     fun h => q10)) }
                                                   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 2 q9 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 3 (Ray.tr Z) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q4 11 rfl rfl)
                                                     (Tropic.Op.subRow q3 q4 (Ray.tr Z))
                                                   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 4 q10 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) _ _ (Tropic.spot_intro q3 q11 3 (Ray.tr Z) 11 rfl rfl)
                                                     (Tropic.Op.subRow q3 (Ray.tr Z) q5)
                                                   have q14 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                                   have q17 := @Iff.mp _ (Tropic.Good q3 true true q9) (Tropic.Op.leSub q3 q4 (Ray.tr Z)) (And.left (Pale.value p))
                                                   have q18 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q11 2 q9 11 rfl rfl) q17
                                                   have q19 := @Iff.mp (Ray.tr Z ≤ 1) (Tropic.Good q3 true true q10) (Tropic.Op.leSub q3 (Ray.tr Z) q5) (And.right (Pale.value p))
                                                   have q20 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q3 q11 4 q10 11 rfl rfl) q19
                                                   have q21 := Tropic.Lin.plus q3 q11 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q20
                                                   have q28 := Tropic.Mag.twoMark q3 (Scale.res G (Scale.v accuracy))
                                                   have q30 := Tropic.checked q3 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                                   have q32 := fun (q1 : ¬Ray.Mild (aim G) Z) => have q6 := (Tropic.Step.cmp_z q3 (Scale.res G (Scale.v accuracy)) q4 q5 q1 :); have q7 := (Tropic.Step.cmp_link q3 (Scale.res G
                                                     (Q 505000000)) q4 q5 z q6 :); have q25 := (fun (q22 : Tropic.Good q3 true true q4) => have q23 := (Tropic.Step.sign_zero q3 q4 (@Ray.energy_nonneg G κ C (room Ω pos) Z) q22 :);
                                                     (Tropic.Step.cmp_z q3 (Scale.res G (Scale.v accuracy)) q4 q5 q1 q23 :) :); have q27 := (fun (q8 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) q4 q5) =>
                                                     have q15 := (Tropic.Lin.ofSmall q3 q11 true q4 true q5 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) q8 :); have q16 := (Tropic.Lin.plus q3 q11 true q4
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) q14 (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 11 0))) q15 :); (Tropic.Lin.finish q3 q11 true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))))
                                                     (Tropic.Lin.plus _ _ _ _ _ q16 _ q21) 0 (@Tropic.checked q3 q11 _ 11 rfl rfl) q25 :) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q11 1 q4 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) (Classical.byContradiction q27) q6 q28 :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q11 0 q5 11 rfl rfl) _ _
                                                     (Tropic.spot_intro q3 q11 1 q4 11 rfl rfl) q1 q7 _ q29 q30 :); (Tropic.Mag.finish _ _ q31 :)
                                                   exact Classical.byContradiction q32))
  rw [show (f.constant _).pair Z = G.res' f.val (by (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 _ _ _
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     let q5 := Q 503000000
                                                     let q6 := Tropic.Step.zero q4
                                                     have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Q_large _))
                                                       (Tropic.Step.of_zero q4 q5 true q2)
                                                     let q9 := Scale.v accuracy
                                                     let q10 := Tropic.Step.one q4
                                                     have q11 := Tropic.Step.cmp_link q4 q9 q5 q10 (@And.right _ _ (@QS_cmp _)) q8
                                                     have q12 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 510000000 rfl
                                                     let q13 := Q 505000000
                                                     have q14 := @Iff.mp _ (¬Tropic.Cmp q4 q13 (Q 510000000) q10) (@Iff.refl _) (Q_gap q12)
                                                     let q15 := Tropic.Step.cost q4 q9
                                                     have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q17 := Tropic.Op.sub q4 2 q9
                                                     let q18 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q15) fun h => q10) (Tropic.fork q4 2 (fun h => q9) fun h =>
                                                                                        Q 510000000)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => f.val) fun h => q13) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q13) (Tropic.fork q4 7
                                                       (fun h => 2) fun h => q17))) }
                                                     have q19 := Tropic.spot_intro q4 q18 3 (Q 510000000) 11 rfl rfl
                                                     let q20 := Tropic.Mag.join q4 (Tropic.Mag.join q4 q13 (Scale.v G)) q5
                                                     have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q20)
                                                     have q22 := Tropic.Mag.weak _ _ _ _ _ _ q19 _ _ (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q21)
                                                     have q23 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                                     have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl) _ _ q19 q14 q11 _ q22 q23
                                                     have q27 := fun (q25 : Tropic.Good q4 false false f.val) => @Iff.mp (0 < f.val) (¬Tropic.Good q4 true true f.val) (Tropic.Op.ltNot q4 q6 f.val) (@And.left _ _ (@fuel_spec f))
                                                       (Tropic.Step.of_zero q4 f.val true q25)
                                                     have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl)
                                                     have q29 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q28)
                                                     let q31 := Tropic.Step.two q4
                                                     have q32 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q28)
                                                     have q35 := fun (q33 : Tropic.Good q4 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q33)
                                                     have q43 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q4 q18 _ (@Tropic.Lin.rscale q4 q18 _ _ (@Tropic.spot_intro q4 q18 7 _ 11 rfl rfl) q10 _
                                                       (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q18 q17 _ (@Tropic.spot_intro q4 q18 8 q17 11 rfl rfl) q9 _
                                                       (Tropic.spot_intro q4 q18 2 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q18 7 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q9)))
                                                     have q45 := @Iff.mp _ (Tropic.Good q4 true true q17) (Tropic.Op.leSub q4 2 q9) (Scale.two_le (QS 503000000))
                                                     have q46 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q18 8 q17 11 rfl rfl) q45
                                                     have q49 := fun (q42 : ¬Tropic.Promo q4 true q10 q9) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q9 11 rfl rfl) q42 :);
                                                       have q47 := (Tropic.Lin.plus q4 q18 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q46 :);
                                                       (Tropic.Lin.finish q4 q18 true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q47) 1 (@Tropic.checked q4 q18 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                     have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
                                                     have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                       (Tropic.Step.cmp_link _ q31 _ _ q50 q11) (@Tropic.Mag.rightMark q4 q20 _ q5 (Tropic.Mag.rootMark q4 q20))
                                                     have q56 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q18 6 _ 11 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q21)
                                                     have q57 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
                                                     have q58 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q13 q10) (@Iff.refl _) (Q_gap q57)
                                                     have q59 := Tropic.spot_intro q4 q18 6 (Tropic.Step.cost q4 q13) 11 rfl rfl
                                                     have q60 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q4 q18 5 q13 11 rfl rfl) _ _ q59 (Tropic.Step.cost_lb q4 q13) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.twoMark q4 q20)
                                                     have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q28) _ (Tropic.Mag.plus _ _ _ _ q56 _ q60)
                                                     have q62 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                                                     have q63 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q18 5 q13 11 rfl rfl) q58 q11 _ q61 q62
                                                     have q65 := fun (q1 : ¬Scale.Mod G f.val) => have q40 := (fun (q30 : Tropic.Cmp q4 q31 q15 q10) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q15 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl) q30 q35 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q37 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q15 11 rfl rfl) _
                                                       (Tropic.Mag.plus _ _ _ _ q32 _ q36) (@Tropic.checked q4 q18 _ 11 rfl rfl) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 f.val 11 rfl rfl) _ _
                                                       (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl) (And.left (@And.right _ _ (@fuel_spec f))) q27 q37 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q18 4 f.val 11 rfl rfl) q1 q11 _ q38 (@Tropic.checked q4 q18 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :);
                                                       have q41 := (Tropic.Mag.weak q4 q18 q20 q31 q15 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q4 q18 0 q15 11 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 11 2))
                                                       (Tropic.spot_intro q4 q18 2 q9 11 rfl rfl) (Tropic.Step.cost_ub _ _ q40) q35 (Tropic.Mag.twoMark q4 q20) :); have q52 := (Tropic.Mag.plus _ _ _ _ q29 _
                                                       (Tropic.Mag.plus _ _ _ _ q41 _ q51) :); have q53 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 0 q15 11 rfl rfl) _ q52 (@Tropic.checked q4 q18 _ 11 rfl rfl) :);
                                                       have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 4 f.val 11 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl) (And.left (@And.right _ _
                                                       (@fuel_spec f))) q27 q53 :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q18 4 f.val 11 rfl rfl) q1 q11 _ q54
                                                       (@Tropic.checked q4 q18 _ 11 rfl rfl) :); have q64 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q55) q63 :); (Tropic.Mag.finish _ _ q64 :)
                                                     exact Classical.byContradiction q65)) * Z.tr by
    unfold Fuel.constant; (suffices q0 : ∀ (w : NSA.Obj.El Ω), Obj.Flag.pair (Obj.const V f.val (Fuel.constant._proof_1 f)) (Z.val w) = Scale.res' G f.val (Classical.byContradiction fun h =>
                             (fun h h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11 h_12 h_13 =>
                             Tropic.Mag.finish { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Mag.joinOut { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000) (Scale.v G)) (Q 503000000)
                             (Tropic.Mag.joinOut { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Q 505000000) (Scale.v G)
                             (Tropic.Mag.forceOut { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Q 505000000) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)) (Q 510000000) (Tropic.Pack.spot (Nat.pow 11 3))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 3 (Q 510000000) 11 (Eq.refl (Q 510000000))
                             (Eq.refl 11)) h_4 h_5 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))
                             (Tropic.Mag.weak { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Scale.v G) (Q 510000000) (Tropic.Pack.spot (Nat.pow 11 3))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 3 (Q 510000000) 11 (Eq.refl (Q 510000000))
                             (Eq.refl 11)) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)) h_6 h_7
                             (Tropic.Mag.rightMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Q 505000000) (Scale.v G)
                             (Tropic.Mag.leftMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000) (Scale.v G)) (Q 503000000)
                             (Tropic.Mag.rootMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000))))))
                             (Tropic.checked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 (Eq.refl 11) (Eq.refl true)))
                             (Tropic.Mag.forceOut { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Scale.v G) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)) f.val (Tropic.Pack.spot (Nat.pow 11 4))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 4 f.val 11 (Eq.refl f.val) (Eq.refl 11)) h_8 h_5
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))
                             (Tropic.Mag.weak { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Scale.v accuracy) f.val (Tropic.Pack.spot (Nat.pow 11 4))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 4 f.val 11 (Eq.refl f.val) (Eq.refl 11))
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)) h_9 h_10
                             (Tropic.Mag.forceMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Scale.v accuracy) (Tropic.Pack.spot (Nat.pow 11 0))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 0
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) 11 (Eq.refl
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy))) (Eq.refl 11)) (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))
                             (Tropic.Mag.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))
                             (Tropic.Mag.ofUnit { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))
                             (Tropic.Mag.negUnit { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.Mag.ofOne { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                             (Tropic.Mag.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                             (Tropic.Mag.weak { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) (Tropic.Pack.spot (Nat.pow 11 0))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 0
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) 11 (Eq.refl
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy))) (Eq.refl 11)) (Scale.v accuracy) (Tropic.Pack.spot
                             (Nat.pow 11 2)) (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 2 (Scale.v accuracy) 11 (Eq.refl (Scale.v accuracy))
                             (Eq.refl 11)) h h_1 (Tropic.Mag.twoMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
                             (Tropic.Mag.weak { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Q 503000000) (Scale.v accuracy) (Tropic.Pack.spot (Nat.pow 11 2))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 2 (Scale.v accuracy) 11 (Eq.refl (Scale.v accuracy))
                             (Eq.refl 11)) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)) h_2 h_3
                             (Tropic.Mag.rightMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000) (Scale.v G)) (Q 503000000)
                             (Tropic.Mag.rootMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)))))))
                             (Tropic.checked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 (Eq.refl 11) (Eq.refl true))))
                             (Tropic.checked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) 11 (Eq.refl 11) (Eq.refl true))))
                             (Tropic.Mag.forceOut { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Q 503000000) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)) (Q 505000000) (Tropic.Pack.spot (Nat.pow 11 5))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 5 (Q 505000000) 11 (Eq.refl (Q 505000000))
                             (Eq.refl 11)) h_11 h_5 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))
                             (Tropic.Mag.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.Mag.ofUnit { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.Mag.ofOne { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                             (Tropic.Mag.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))
                             (Tropic.Mag.marked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Q 505000000) (Tropic.Pack.spot (Nat.pow 11 6))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 6
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)) 11 (Eq.refl
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))) (Eq.refl 11))
                             (Tropic.Mag.leftMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Q 505000000) (Scale.v G)
                             (Tropic.Mag.leftMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000) (Scale.v G)) (Q 503000000)
                             (Tropic.Mag.rootMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))
                             (Tropic.Mag.weak { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000)) (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Q 505000000) (Tropic.Pack.spot (Nat.pow 11 5))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 5 (Q 505000000) 11 (Eq.refl (Q 505000000))
                             (Eq.refl 11)) (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)) (Tropic.Pack.spot (Nat.pow 11 6))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 6
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)) 11 (Eq.refl
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))) (Eq.refl 11)) h_12 h_13
                             (Tropic.Mag.twoMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Scale.v G)) (Q 503000000))))))
                             (Tropic.checked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 (Eq.refl 11) (Eq.refl true)))))
                             (Tropic.Step.cost_ub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy) fun h_1 => (fun h_2 => (fun h h_3 h_4 h_5 h_6 h_7 =>
                             Tropic.Mag.finish { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G)
                             (Tropic.Mag.forceOut { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Scale.v G) (Scale.v G)
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)) f.val (Tropic.Pack.spot (Nat.pow 11 4))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 4 f.val 11 (Eq.refl f.val) (Eq.refl 11)) h_4 h_5
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))
                             (Tropic.Mag.weak { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Scale.v G) (Scale.v accuracy) f.val (Tropic.Pack.spot
                             (Nat.pow 11 4)) (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 4 f.val 11 (Eq.refl f.val) (Eq.refl 11))
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)) h_6 h_7
                             (Tropic.Mag.forceMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Scale.v G) (Scale.v accuracy) (Tropic.Pack.spot
                             (Nat.pow 11 0)) (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 0
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) 11 (Eq.refl
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy))) (Eq.refl 11)) (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
                             (Tropic.Mag.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 11 1))) (Tropic.Mag.ofUnit { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 11 1))) (Tropic.Mag.negUnit { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.Mag.ofOne { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                             (Tropic.Mag.weak { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Scale.v G)
                             (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) (Tropic.Pack.spot (Nat.pow 11 0))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 0
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) 11 (Eq.refl
                             (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy))) (Eq.refl 11))
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)) h h_3
                             (Tropic.Mag.twoMark { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G))))
                             (Tropic.checked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))) 11 (Eq.refl 11)
                             (Eq.refl true)))) (Tropic.checked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) 11 (Eq.refl 11)
                             (Eq.refl true)))) h_2 ((fun h h_3 => h
                             (Tropic.Step.of_zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) true h_3))
                             (Tropic.Step.cost_pos { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy))) h
                             (Tropic.Step.cmp_link { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy) (Q 503000000)
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (QS_cmp 503000000).right ((fun h h_3 => h
                             (Tropic.Step.of_zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 503000000) true h_3))
                             ((Tropic.Op.ltNot { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                             (Q 503000000)).mp (Q_large 503000000).left))) (fuel_spec f).right.left ((fun h h_3 => h
                             (Tropic.Step.of_zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } f.val true h_3))
                             ((Tropic.Op.ltNot { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) f.val).mp
                             (fuel_spec f).left))) h_1) ((fun h h_1 => h
                             (Tropic.Step.of_zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) true h_1))
                             (Tropic.Step.cost_pos { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy))) (QS_cmp 503000000).left
                             (Tropic.Step.cmp_link { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Scale.v accuracy)
                             (Tropic.Step.promo_cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                             (Scale.v accuracy) true ((fun h h_1 => Classical.byContradiction fun h_2 => (fun h h_3 h_4 =>
                             Tropic.Lin.finish { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } true
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) true (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8))
                             (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                             (Nat.pow 11 8))))) (Tropic.Lin.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } true
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
                             (Tropic.Lin.ofZero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } true
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
                             (Tropic.Lin.rzPlus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2)))
                             (Tropic.Lin.rscale { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 2 (Tropic.Pack.spot (Nat.pow 11 7))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 7 2 11 (Eq.refl 2) (Eq.refl 11))
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 1
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) 11 (Eq.refl
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl 11)) 1 2
                             (Tropic.Op.castRow { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8))
                             (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))
                             (Tropic.Lin.radd { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)) (Tropic.Pack.spot (Nat.pow 11 8))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 8
                             (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)) 11 (Eq.refl
                             (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy))) (Eq.refl 11)) (Scale.v accuracy) (Tropic.Pack.spot
                             (Nat.pow 11 2)) (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 2 (Scale.v accuracy) 11 (Eq.refl (Scale.v accuracy))
                             (Eq.refl 11)) 2 (Tropic.Pack.spot (Nat.pow 11 7))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 7 2 11 (Eq.refl 2) (Eq.refl 11))
                             (Tropic.Op.subRow { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy))))) (Tropic.Pack.plus (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))
                             (Tropic.Lin.plus { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } true
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                             (Tropic.Lin.ofNotPromo { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2
                             (Scale.v accuracy)))) } (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) true (Scale.v accuracy) (Tropic.Pack.spot
                             (Nat.pow 11 2)) (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 2 (Scale.v accuracy) 11 (Eq.refl (Scale.v accuracy))
                             (Eq.refl 11)) h) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))
                             (Tropic.Lin.ofGood { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } true
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) true
                             (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)) (Tropic.Pack.spot (Nat.pow 11 8))
                             (Tropic.spot_intro { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } 8
                             (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)) 11 (Eq.refl
                             (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy))) (Eq.refl 11)) h_3))) 1
                             (Tropic.checked { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 3 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 0 (fun h => Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy)) fun h => Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (fun h => Scale.v accuracy) fun h => Q 510000000)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 5
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 4 (fun h => f.val) fun h => Q 505000000)
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 6 (fun h =>
                             Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 7 (fun h => 2) fun h =>
                             Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)))) } (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 2))) 11 (Eq.refl 11) (Eq.refl true)) h_4) h_2 h h_1)
                             ((Tropic.Op.leSub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } 2 (Scale.v accuracy)).mp (Scale.two_le (QS 503000000)))
                             (Tropic.Step.pos_one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })))
                             (Tropic.Step.cmp_link { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy) (Q 503000000)
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (QS_cmp 503000000).right ((fun h h_1 => h
                             (Tropic.Step.of_zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 503000000) true h_1))
                             ((Tropic.Op.ltNot { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                             (Q 503000000)).mp (Q_large 503000000).left)))) ((Iff.refl ¬Grow (Q 505000000) (Q 510000000) 1).mp (Q_gap (Nat.le_of_ble_eq_true (Eq.refl true))))
                             (Tropic.Step.cmp_link { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v accuracy) (Q 503000000)
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (QS_cmp 503000000).right ((fun h h_1 => h
                             (Tropic.Step.of_zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 503000000) true h_1))
                             ((Tropic.Op.ltNot { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
                             (Q 503000000)).mp (Q_large 503000000).left))) tall (Tropic.Step.cmp_z { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000)
                             (Q 510000000) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) ((Iff.refl ¬Grow (Q 505000000) (Q 510000000) 1).mp (Q_gap
                             (Nat.le_of_ble_eq_true (Eq.refl true))))) h (fuel_spec f).right.left ((fun h h_1 => h
                             (Tropic.Step.of_zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } f.val true h_1))
                             ((Tropic.Op.ltNot { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) f.val).mp
                             (fuel_spec f).left)) ((Iff.refl ¬Grow (Q 503000000) (Q 505000000) 1).mp (Q_gap (Nat.le_of_ble_eq_true (Eq.refl true))))
                             (Tropic.Step.cost_lb { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 505000000))
                             (Tropic.Step.cmp_z { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q 503000000) (Q 505000000)
                             (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) ((Iff.refl ¬Grow (Q 503000000) (Q 505000000) 1).mp (Q_gap
                             (Nat.le_of_ble_eq_true (Eq.refl true)))))) * Obj.Flag.tr (Z.val w) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1 qi2 qi3 qi4
                              have q1 := @Fuel.constant._proof_1 _ qi1 f
                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                              let q6 := Q 503000000
                              let q7 := Tropic.Step.zero q5
                              have q9 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q7 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
                              let q10 := Tropic.Step.one q5
                              have q11 := Tropic.Step.cmp_link q5 (Scale.v accuracy) q6 q10 (@And.right _ _ (@QS_cmp _)) q9
                              have q12 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 510000000 rfl
                              have q13 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 505000000) (Q 510000000) q10) (@Iff.refl _) (Q_gap q12)
                              let q14 := Tropic.Step.cost q5 (Scale.v accuracy)
                              have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                              have q16 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v accuracy) fun h => Q 510000000))
                                                                    (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => f.val) fun h => Q 505000000) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 505000000)) (Tropic.fork q5 7 (fun h => 2)
                                fun h => Tropic.Op.sub q5 2 (Scale.v accuracy)))) }) 3 (Q 510000000) 11 rfl rfl
                              have q17 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v accuracy) fun h => Q 510000000))
                                                                    (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => f.val) fun h => Q 505000000) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 505000000)) (Tropic.fork q5 7 (fun h => 2)
                                fun h => Tropic.Op.sub q5 2 (Scale.v accuracy)))) }) 1 q10 11 rfl rfl
                              have q18 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 505000000) (Scale.v G)) q6)
                              have q19 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
                              have q20 := Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q17 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) q19
                              have q21 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v accuracy) fun h => Q 510000000))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => f.val) fun h => Q 505000000) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 505000000)) (Tropic.fork q5 7 (fun h => 2)
                                fun h => Tropic.Op.sub q5 2 (Scale.v accuracy)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                              have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q16 q13 q11 _ q20 q21
                              have q25 := fun (q23 : Tropic.Good q5 false false f.val) => @Iff.mp (0 < f.val) (¬Tropic.Good q5 true true f.val) (Tropic.Op.ltNot q5 q7 f.val) (@And.left _ _ (@fuel_spec f))
                                (Tropic.Step.of_zero q5 f.val true q23)
                              let q27 := Tropic.Step.two q5
                              have q30 := fun (q28 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q28)
                              have q37 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v accuracy) fun h => Q 510000000))
                                                                    (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => f.val) fun h => Q 505000000) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 505000000)) (Tropic.fork q5 7 (fun h => 2)
                                fun h => Tropic.Op.sub q5 2 (Scale.v accuracy)))) }) 0 q14 11 rfl rfl
                              have q38 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v accuracy) fun h => Q 510000000))
                                                                    (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => f.val) fun h => Q 505000000) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 505000000)) (Tropic.fork q5 7 (fun h => 2)
                                fun h => Tropic.Op.sub q5 2 (Scale.v accuracy)))) }) 2 (Scale.v accuracy) 11 rfl rfl
                              have q39 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 505000000) (Scale.v G)) q6)
                              have q42 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) q10 _ q17 1 2 (@Tropic.Op.castRow q5 2)) _
                                (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) _ _ q38 _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                              have q43 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v accuracy) fun h => Q 510000000))
                                                                    (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => f.val) fun h => Q 505000000) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 505000000)) (Tropic.fork q5 7 (fun h => 2)
                                fun h => Tropic.Op.sub q5 2 (Scale.v accuracy)))) }) 8 (Tropic.Op.sub q5 2 (Scale.v accuracy)) 11 rfl rfl
                              have q44 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v accuracy))) (Tropic.Op.leSub q5 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
                              have q47 := fun (q41 : ¬Tropic.Promo q5 true q10 (Scale.v accuracy)) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q41)
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q43 q44) :);
                                (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v accuracy) fun h => Q 510000000))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => f.val) fun h => Q 505000000) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 505000000)) (Tropic.fork q5 7 (fun h => 2) fun h =>
                                   Tropic.Op.sub q5 2 (Scale.v accuracy)))) }) true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1)
                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 1
                                   (@Tropic.checked q5 _ _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                              have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
                              have q49 := Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ q17 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q27 _ _ q48 q11) (@Tropic.Mag.rightMark q5 _ _ q6 q18)
                              have q54 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
                              have q55 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 505000000) q10) (@Iff.refl _) (Q_gap q54)
                              have q56 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v accuracy) fun h => Q 510000000))
                                                                    (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => f.val) fun h => Q 505000000) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 505000000)) (Tropic.fork q5 7 (fun h => 2)
                                fun h => Tropic.Op.sub q5 2 (Scale.v accuracy)))) }) 5 (Q 505000000) 11 rfl rfl
                              have q57 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v accuracy) fun h => Q 510000000))
                                                                    (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => f.val) fun h => Q 505000000) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 505000000)) (Tropic.fork q5 7 (fun h => 2)
                                fun h => Tropic.Op.sub q5 2 (Scale.v accuracy)))) }) 6 (Tropic.Step.cost q5 (Q 505000000)) 11 rfl rfl
                              have q58 := Tropic.Mag.weak _ _ _ q27 _ _ q56 _ _ q57 (Tropic.Step.cost_lb q5 (Q 505000000)) (Tropic.Step.cmp_z _ _ _ _ q55) q39
                              have q59 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 6 _ 11 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18))) _ q58
                              have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q17)) _ q59
                              have q61 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q10) (Tropic.fork q5 2 (fun h => Scale.v accuracy) fun h => Q 510000000))
                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => f.val) fun h => Q 505000000) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Q 505000000)) (Tropic.fork q5 7 (fun h => 2)
                                fun h => Tropic.Op.sub q5 2 (Scale.v accuracy)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 11 5))))))) 11 rfl rfl
                              have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q56 q55 q11 _ q60 q61
                              have q64 := fun (q2 : ¬Scale.Mod G f.val) => have q36 := (fun (q26 : Tropic.Cmp q5 q27 q14 q10) => have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q14 11 rfl rfl) _ _ q17 q26 q30
                                (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q32 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q17))) _ q31 :);
                                have q33 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q14 11 rfl rfl) _ q32 (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _
                                (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) _ _ q17 (And.left (@And.right _ _ (@fuel_spec f))) q25 q33 :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
                                (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q2 q11 _ q34 (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q40 := (Tropic.Mag.weak _ _ _ q27 _ _ q37 _ _ q38
                                (Tropic.Step.cost_ub _ _ q36) q30 q39 :); have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q17))) _
                                (Tropic.Mag.plus _ _ _ _ q40 _ q49) :); have q51 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q14 11 rfl rfl) _ q50 (@Tropic.checked q5 _ _ 11 rfl rfl) :);
                                have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) _ _ q17 (And.left (@And.right _ _ (@fuel_spec f))) q25 q51 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _
                                (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q2 q11 _ q52 (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q63 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q53) q62 :); (Tropic.Mag.finish _ _ q63 :)
                              have q65 := Classical.byContradiction q64
                              have q66 := @id (∀ (w : NSA.Obj.El (room Ω pos).Ω), Obj.Flag.pair ((const (room Ω pos) f.val q1).val w) (Z.val w) = Scale.res' G f.val q65 * Obj.Flag.tr (Z.val w)) q0
                              exact Stat.same (@Ray.stat_pair G κ C _ _ Z) (@Stat.mul G κ C _ _ _ (@Ray.stat_tr G κ C _ Z) _) q66)); intro w; 
                                                       (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → f.val * x = f.val * x from (by
                                                           set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1 qi2 qi3 qi4
                                                           let q1 := Z.val w
                                                           have q2 := @Obj.Stage.Eval.const _ κ C ((room Ω pos).V w) q1 q1 (Obj.stageOf q1 q1) _ (@Fuel.constant._proof_1 _ qi1 f)
                                                           have q3 := @Obj.Stage.Eval.x G κ C ((room Ω pos).V w) q1 q1 (Obj.stageOf q1 q1)
                                                           have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                           let q8 := Q 503000000
                                                           let q9 := Tropic.Step.zero q7
                                                           have q11 := fun (q5 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q9 q8) (@And.left _ _ (@Q_large _))
                                                             (Tropic.Step.of_zero q7 q8 true q5)
                                                           let q12 := Scale.v accuracy
                                                           let q13 := Tropic.Step.one q7
                                                           have q14 := Tropic.Step.cmp_link q7 q12 q8 q13 (@And.right _ _ (@QS_cmp _)) q11
                                                           have q15 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 510000000 rfl
                                                           let q16 := Q 505000000
                                                           have q17 := @Iff.mp _ (¬Tropic.Cmp q7 q16 (Q 510000000) q13) (@Iff.refl _) (Q_gap q15)
                                                           let q18 := Tropic.Step.cost q7 q12
                                                           have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q20 := Tropic.Op.sub q7 2 q12
                                                           let q21 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q18) fun h => q13) (Tropic.fork q7 2 (fun h => q12) fun h =>
                                                                                              Q 510000000)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => f.val) fun h => q16) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q16)
                                                             (Tropic.fork q7 7 (fun h => 2) fun h => q20))) }
                                                           have q22 := Tropic.spot_intro q7 q21 3 (Q 510000000) 11 rfl rfl
                                                           let q23 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q16 (Scale.v G)) q8
                                                           have q24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q23)
                                                           have q25 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.rightMark _ _ _ _ q24)
                                                           have q26 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                                           have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl) _ _ q22 q17 q14 _ q25 q26
                                                           have q30 := fun (q28 : Tropic.Good q7 false false f.val) => @Iff.mp (0 < f.val) (¬Tropic.Good q7 true true f.val) (Tropic.Op.ltNot q7 q9 f.val) (@And.left _ _ (@fuel_spec f))
                                                             (Tropic.Step.of_zero q7 f.val true q28)
                                                           have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl)
                                                           have q32 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q31)
                                                           let q34 := Tropic.Step.two q7
                                                           have q35 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q31)
                                                           have q38 := fun (q36 : Tropic.Good q7 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q36)
                                                           have q46 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q7 q21 _ (@Tropic.Lin.rscale q7 q21 _ _ (@Tropic.spot_intro q7 q21 7 _ 11 rfl rfl) q13 _
                                                             (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _ (@Tropic.Lin.radd q7 q21 q20 _ (@Tropic.spot_intro q7 q21 8 q20 11 rfl rfl) q12 _
                                                             (Tropic.spot_intro q7 q21 2 q12 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 7 _ 11 rfl rfl) (@Tropic.Op.subRow q7 _ q12)))
                                                           have q48 := @Iff.mp _ (Tropic.Good q7 true true q20) (Tropic.Op.leSub q7 2 q12) (Scale.two_le (QS 503000000))
                                                           have q49 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q21 8 q20 11 rfl rfl) q48
                                                           have q52 := fun (q45 : ¬Tropic.Promo q7 true q13 q12) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 2 q12 11 rfl rfl) q45 :);
                                                             have q50 := (Tropic.Lin.plus q7 q21 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q49 :);
                                                             (Tropic.Lin.finish q7 q21 true q13 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q50) 1 (@Tropic.checked q7 q21 _ 11 rfl rfl)
                                                                (Tropic.Step.pos_one q7) :)
                                                           have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
                                                           have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                             (Tropic.Step.cmp_link _ q34 _ _ q53 q14) (@Tropic.Mag.rightMark q7 q23 _ q8 (Tropic.Mag.rootMark q7 q23))
                                                           have q59 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q21 6 _ 11 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q24)
                                                           have q60 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
                                                           have q61 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q16 q13) (@Iff.refl _) (Q_gap q60)
                                                           have q62 := Tropic.spot_intro q7 q21 6 (Tropic.Step.cost q7 q16) 11 rfl rfl
                                                           have q63 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q7 q21 5 q16 11 rfl rfl) _ _ q62 (Tropic.Step.cost_lb q7 q16) (Tropic.Step.cmp_z _ _ _ _ q61)
                                                             (Tropic.Mag.twoMark q7 q23)
                                                           have q64 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q31) _ (Tropic.Mag.plus _ _ _ _ q59 _ q63)
                                                           have q65 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                                                           have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl) _ _ (Tropic.spot_intro q7 q21 5 q16 11 rfl rfl) q61 q14 _ q64 q65
                                                           have q68 := fun (q4 : ¬Scale.Mod G f.val) => have q43 := (fun (q33 : Tropic.Cmp q7 q34 q18 q13) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q7 q21 0 q18 11 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl) q33 q38 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                                                             have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q18 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q35 _ q39) (@Tropic.checked q7 q21 _ 11 rfl rfl) :);
                                                             have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 4 f.val 11 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl) (And.left (@And.right _ _
                                                             (@fuel_spec f))) q30 q40 :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q21 4 f.val 11 rfl rfl) q4 q14 _ q41 (@Tropic.checked q7 q21 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q42 :) :);
                                                             have q44 := (Tropic.Mag.weak q7 q21 q23 q34 q18 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q7 q21 0 q18 11 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 11 2))
                                                             (Tropic.spot_intro q7 q21 2 q12 11 rfl rfl) (Tropic.Step.cost_ub _ _ q43) q38 (Tropic.Mag.twoMark q7 q23) :); have q55 := (Tropic.Mag.plus _ _ _ _ q32 _
                                                             (Tropic.Mag.plus _ _ _ _ q44 _ q54) :); have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q18 11 rfl rfl) _ q55 (@Tropic.checked q7 q21 _ 11 rfl rfl) :);
                                                             have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 4 f.val 11 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl) (And.left (@And.right _ _
                                                             (@fuel_spec f))) q30 q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q13 11 rfl rfl) _ _
                                                             (Tropic.spot_intro q7 q21 4 f.val 11 rfl rfl) q4 q14 _ q57 (@Tropic.checked q7 q21 _ 11 rfl rfl) :); have q67 := (Tropic.Mag.joinOut _ _ _ _
                                                             (Tropic.Mag.joinOut _ _ _ _ q27 q58) q66 :); (Tropic.Mag.finish _ _ q67 :)
                                                           have q69 := Obj.Stage.scalar_rep _ (Classical.byContradiction q68)
                                                           have q70 := Obj.Stage.eq (Obj.Stage.Eval.pair q2 q3) (Obj.Stage.Val.mul_l (Obj.Stage.Eval.tr q3) q69)
                                                           exact Obj.Stage.finish _ q70 q0)); intros; ring] at e
  have u : d.tap (ipair live i) plus Z =ₐ[aim G] G.res f.val * Z.tr := by
    unfold tap
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q2 := punch G * Ray.pair (X d (ipair live i) plus) Z
     let q3 := Ray.pair (Wind d (ipair live i) plus) Z - q2
     let q4 := Scale.res G f.val * Ray.tr Z
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Q 503000000
     let q9 := Tropic.Step.zero q7
     have q11 := fun (q5 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q9 q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q8 true q5)
     let q12 := Scale.v accuracy
     let q13 := Tropic.Step.one q7
     have q14 := Tropic.Step.cmp_link q7 q12 q8 q13 (@And.right _ _ (@QS_cmp _)) q11
     have q15 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 510000000 rfl
     let q16 := Q 505000000
     let q17 := Q 510000000
     have q18 := @Iff.mp _ (¬Tropic.Cmp q7 q16 q17 q13) (@Iff.refl _) (Q_gap q15)
     let q19 := Scale.R.val (Scale.res G q12)
     let q20 := q12 - q19
     let q21 := Tropic.Step.cost q7 q19
     let q22 := Q 504000000
     let q23 := Tropic.Step.cost q7 q12
     let q24 := Scale.R.val (Ray.pair (X d (ipair live i) plus) Z)
     let q25 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q24 (@Scale.R.val G 0)
     let q26 := Scale.R.val q3 - Scale.R.val q4
     let q27 := Tropic.Op.mul q7 q24 q22
     let q28 := Scale.R.val (punch G) * q24
     let q29 := Scale.R.val (Scale.res G q16)
     let q30 := Scale.R.val (Ray.pair (Vane d live plus) Z)
     let q33 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q34 := Tropic.Step.zero q33
     have q36 := fun (q32 : Tropic.Good q33 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q33 true true q8) (Tropic.Op.ltNot q33 q34 q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q33 q8 true q32)
     let q37 := Tropic.Step.one q33
     have q38 := Tropic.Step.cmp_link q33 q12 q8 q37 (@And.right _ _ (@QS_cmp _)) q36
     have q39 := @Iff.mp _ (¬Tropic.Cmp q33 q16 q17 q37) (@Iff.refl _) (Q_gap q15)
     let q40 := Tropic.Step.cost q33 q12
     have q41 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q42 := Tropic.Op.sub q33 2 q12
     let q43 : (Tropic.Basis q33) := { base := 11, env := Tropic.fork q33 3 (Tropic.fork q33 1 (Tropic.fork q33 0 (fun h => q40) fun h => q37) (Tropic.fork q33 2 (fun h => q12) fun h => q17)) (Tropic.fork q33 5 (Tropic.fork q33 4 (fun h =>
       f.val) fun h => q16) (Tropic.fork q33 6 (fun h => Tropic.Step.cost q33 q16) (Tropic.fork q33 7 (fun h => 2) fun h => q42))) }
     let q44 := Tropic.Mag.join q33 (Tropic.Mag.join q33 q16 (Scale.v G)) q8
     have q45 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q33 q44)
     have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q33 q43 3 q17 11 rfl rfl) _ _ (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.rightMark _ _ _ _ q45)
     have q47 := Tropic.checked q33 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
     have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl) _ _ (Tropic.spot_intro q33 q43 3 q17 11 rfl rfl) q39 q38 _ q46 q47
     have q51 := fun (q49 : Tropic.Good q33 false false f.val) => @Iff.mp (0 < f.val) (¬Tropic.Good q33 true true f.val) (Tropic.Op.ltNot q33 q34 f.val) (@And.left _ _ (@fuel_spec f)) (Tropic.Step.of_zero q33 f.val true q49)
     have q52 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl)
     have q53 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q52)
     let q55 := Tropic.Step.two q33
     have q56 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q52)
     have q59 := fun (q57 : Tropic.Good q33 false false q40) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q57)
     have q67 := Tropic.Lin.ofZero _ _ true q37 _ (@Tropic.Lin.rzPlus q33 q43 _ (@Tropic.Lin.rscale q33 q43 _ _ (@Tropic.spot_intro q33 q43 7 _ 11 rfl rfl) q37 _ (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl) 1 2 (@Tropic.Op.castRow q33 2)) _
       (@Tropic.Lin.radd q33 q43 q42 _ (@Tropic.spot_intro q33 q43 8 q42 11 rfl rfl) q12 _ (Tropic.spot_intro q33 q43 2 q12 11 rfl rfl) _ _ (@Tropic.spot_intro q33 q43 7 _ 11 rfl rfl) (@Tropic.Op.subRow q33 _ q12)))
     have q69 := @Iff.mp _ (Tropic.Good q33 true true q42) (Tropic.Op.leSub q33 2 q12) (Scale.two_le (QS 503000000))
     have q70 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro q33 q43 8 q42 11 rfl rfl) q69
     have q73 := fun (q66 : ¬Tropic.Promo q33 true q37 q12) => have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q33 q43 2 q12 11 rfl rfl) q66 :); have q71 := (Tropic.Lin.plus q33 q43 true q37 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 2))) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q70 :);
       (Tropic.Lin.finish q33 q43 true q37 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q71) 1 (@Tropic.checked q33 q43 _ 11 rfl rfl)
          (Tropic.Step.pos_one q33) :)
     have q74 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73)
     have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q33 q43 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q55 _ _ q74 q38)
       (@Tropic.Mag.rightMark q33 q44 _ q8 (Tropic.Mag.rootMark q33 q44))
     have q80 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q33 q43 6 _ 11 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q45)
     have q81 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 505000000 rfl
     have q82 := @Iff.mp _ (¬Tropic.Cmp q33 q8 q16 q37) (@Iff.refl _) (Q_gap q81)
     have q83 := Tropic.spot_intro q33 q43 6 (Tropic.Step.cost q33 q16) 11 rfl rfl
     have q84 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q33 q43 5 q16 11 rfl rfl) _ _ q83 (Tropic.Step.cost_lb q33 q16) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q33 q44)
     have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q52) _ (Tropic.Mag.plus _ _ _ _ q80 _ q84)
     have q86 := Tropic.checked q33 q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
     have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl) _ _ (Tropic.spot_intro q33 q43 5 q16 11 rfl rfl) q82 q38 _ q85 q86
     have q89 := fun (q31 : ¬Scale.Mod G f.val) => have q64 := (fun (q54 : Tropic.Cmp q33 q55 q40 q37) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q33 q43 0 q40 11 rfl rfl) _ _
       (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl) q54 q59 (Tropic.Mag.twoMark q33 (Scale.v G)) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q33 q43 0 q40 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q56 _ q60)
       (@Tropic.checked q33 q43 _ 11 rfl rfl) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q33 q43 4 f.val 11 rfl rfl) _ _ (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl) (And.left (@And.right _ _
       (@fuel_spec f))) q51 q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl) _ _ (Tropic.spot_intro q33 q43 4 f.val 11 rfl rfl) q31 q38 _ q62 (@Tropic.checked q33 q43 _ 11 rfl rfl) :);
       (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Mag.weak q33 q43 q44 q55 q40 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q33 q43 0 q40 11 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.spot_intro q33 q43 2 q12 11 rfl rfl) (Tropic.Step.cost_ub _ _ q64) q59 (Tropic.Mag.twoMark q33 q44) :); have q76 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q65 _ q75) :);
       have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q33 q43 0 q40 11 rfl rfl) _ q76 (@Tropic.checked q33 q43 _ 11 rfl rfl) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q33 q43 4 f.val 11 rfl rfl) _ _
       (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl) (And.left (@And.right _ _ (@fuel_spec f))) q51 q77 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q33 q43 1 q37 11 rfl rfl) _ _
       (Tropic.spot_intro q33 q43 4 f.val 11 rfl rfl) q31 q38 _ q78 (@Tropic.checked q33 q43 _ 11 rfl rfl) :); have q88 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q79) q87 :); (Tropic.Mag.finish _ _ q88 :)
     have q90 := Classical.byContradiction q89
     let q91 := q30 - Scale.R.val (Scale.res' G f.val q90 * Ray.tr Z)
     let q92 := Scale.R.val (Ray.pair (Wind d (ipair live i) plus) Z)
     let q93 := q92 - q30
     let q94 := q16 - q29
     let q95 := 2 * clip
     let q96 := Scale.R.val (Scale.res G q95)
     let q97 := q95 - q96
     let q98 := Tropic.Op.mul q7 q24 q97
     let q99 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q13) (Tropic.fork q7 1 (fun h => q17) fun h => q20)) (Tropic.fork q7 3 (fun h => q21)
                                        (Tropic.fork q7 4 (fun h => q19) fun h => q22))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q22) (Tropic.fork q7 7 (fun h => q16) fun h => Tropic.Step.cost q7 q16))
                                        (Tropic.fork q7 9 (fun h => q12) (Tropic.fork q7 10 (fun h => q23) fun h => q8)))) (Tropic.fork q7 17 (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => q25) (Tropic.fork q7 13 (fun h => q26) fun h =>
       q24)) (Tropic.fork q7 15 (fun h => q27) (Tropic.fork q7 16 (fun h => q28) fun h => Tropic.Step.cost q7 q29))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q29) (Tropic.fork q7 19 (fun h => q91) fun h => q93)) (Tropic.fork q7 22
       (Tropic.fork q7 21 (fun h => q94) fun h => q97) (Tropic.fork q7 23 (fun h => q98) fun h => q95)))) }
     let q100 := Tropic.Step.two q7
     let q101 := Tropic.Mag.join q7 q100 (Scale.v G)
     have q102 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q101)
     have q103 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 1 q17 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q18) q102
     have q104 := @Iff.mp _ (¬Tropic.Cmp q7 q100 q17 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q105 := Tropic.checked q7 q99 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 1))))) 17 rfl rfl
     have q106 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 1 q17 17 rfl rfl) q104 q14 _ q103 q105
     have q108 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q100 q8) q22) q16) (Scale.v G))
     have q109 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 1 q17 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.rightMark _ _ _ _ q108)
     have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 1 q17 17 rfl rfl) q104 q14 _ q109 q105
     have q111 := Tropic.spot_intro q7 q99 6 (Tropic.Step.cost q7 q22) 17 rfl rfl
     have q112 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q16 (@Tropic.Mag.leftMark q7 _ _ _ q108))
     have q113 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 504000000 rfl
     have q114 := @Iff.mp _ (¬Tropic.Cmp q7 q8 q22 q13) (@Iff.refl _) (Q_gap q113)
     have q115 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q22 (@Tropic.Mag.leftMark q7 _ _ q16 (@Tropic.Mag.leftMark q7 _ _ _ q108)))
     have q116 := Tropic.Mag.weak _ _ _ q100 _ _ (Tropic.spot_intro q7 q99 5 q22 17 rfl rfl) _ _ q111 (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q114) q115
     have q117 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q111 q112) _ q116
     have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q99 _ _ (@Tropic.Mag.ofOne q7 q99 _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl))) _ q117
     have q119 := Tropic.checked q7 q99 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) 17 rfl rfl
     have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 5 q22 17 rfl rfl) q114 q14 _ q118 q119
     have q121 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 505000000 rfl
     have q122 := @Iff.mp _ (¬Tropic.Cmp q7 q22 q16 q13) (@Iff.refl _) (Q_gap q121)
     have q123 := Tropic.spot_intro q7 q99 8 (Tropic.Step.cost q7 q16) 17 rfl rfl
     have q124 := Tropic.Mag.weak _ _ _ q100 _ _ (Tropic.spot_intro q7 q99 7 q16 17 rfl rfl) _ _ q123 (Tropic.Step.cost_lb q7 q16) (Tropic.Step.cmp_z _ _ _ _ q122) q115
     have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q99 _ q16 _ (@Tropic.spot_intro q7 q99 8 _ 17 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q16 (@Tropic.Mag.leftMark q7 _ _ _ q108))) _ q124
     have q126 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q99 _ _ (@Tropic.Mag.ofOne q7 q99 _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl))) _ q125
     have q127 := Tropic.checked q7 q99 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))))) 17 rfl rfl
     have q128 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 7 q16 17 rfl rfl) q122 q14 _ q126 q127
     have q129 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q110 q120) q128
     have q130 := Tropic.Mag.joinOut _ _ _ _ q129 (@Tropic.Mag.forceOut q7 q99 _ q16 q13 _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q17 _ (Tropic.spot_intro q7 q99 1 q17 17 rfl rfl) q18 q14 _ q109 q105)
     have q132 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl)
     have q133 := Tropic.Mag.ofUnit _ _ q100 _ (Tropic.Mag.negUnit _ _ _ q132)
     have q136 := fun (q134 : Tropic.Good q7 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q134)
     have q140 := @Iff.mp _ (¬Tropic.Cmp q7 q100 q8 q13) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q141 := Tropic.checked q7 q99 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 17 11))))) 17 rfl rfl
     have q143 := fun (q131 : Tropic.Cmp q7 q100 q23 q13) => have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 10 q23 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q131 q136 (Tropic.Mag.rootMark q7 q100) :);
       have q138 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q99 10 q23 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q133 _ q137) (@Tropic.checked q7 q99 _ 17 rfl rfl) :); have q139 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q99 11 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) (@And.right _ _ (@QS_cmp _)) q11 q138 :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q99 11 q8 17 rfl rfl) q140 q14 _ q139 q141 :); (Tropic.Mag.finish _ _ q142 :)
     have q144 := Tropic.Step.cmp_link _ q100 _ _ (Tropic.Step.cost_ub _ _ q143) q136
     have q145 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 _ _ q22 (@Tropic.Mag.leftMark q7 _ _ q16 (@Tropic.Mag.leftMark q7 _ _ _ q108)))
     have q146 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 9 q12 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) (@And.left _ _ (@QS_cmp _)) q144 q145
     have q149 := fun (q107 : ¬Tropic.Cmp q7 (Scale.v G) q12 q13) => have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 9 q12 17 rfl rfl) q107 q14 _ q146
       (@Tropic.checked q7 q99 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q130 q147) :)
     have q150 := Tropic.Op.impApp _ _ (@Scale.res_approx G q12) (Classical.byContradiction q149)
     have q151 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q13 q20) (@Iff.refl _) q150
     let q154 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 q29) q22
     have q155 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q154)
     have q156 := Tropic.Mag.weak q7 q99 q154 q100 q22 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q99 5 q22 17 rfl rfl) (Tropic.Step.cost q7 q22) (Tropic.Pack.spot (Nat.pow 17 6)) q111 (Tropic.Step.cost_lb q7 q22)
       (Tropic.Step.cmp_z _ _ _ _ q114) (Tropic.Mag.twoMark q7 q154)
     have q157 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q111 q155) _ q156
     have q158 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q99 _ _ q132) _ q157
     have q159 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 5 q22 17 rfl rfl) q114 q14 _ q158 q119
     have q161 := @first _ qi1 _ _ _ qi2 qi3 qi4 _ pos _ _ _ _ h l n z plus
     have q163 := fun (q160 : Tropic.Cmp q7 q29 q13 q25) => Iff.mp (@Iff.refl _) q161 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q160)
     let q169 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q170 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q169
     have q171 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q96 _ _ _ 1 q170
     have q172 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q171 (@Eq.refl Bool true)
     let q173 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q96 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q174 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q169
     let q175 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q96 1 q169
     let q176 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q175
     have q177 := Tropic.X.NF.mul q7 q96 q24 q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q173) q174 q176 (@Eq.refl (Hy ℝ) q28) (Tropic.X.NF.atom q7 q96) (Tropic.X.NF.atom q7 q24) q172
     have q179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q175 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q180 := Scale.R.val (Scale.res G f.val)
     let q181 := q180 * Scale.R.val (Ray.tr Z)
     let q182 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Scale.R.val (Ray.tr Z)) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q183 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q182
     have q184 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q180 _ _ _ 1 q183
     have q185 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q184 rfl
     let q186 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q180 1 q182
     let q187 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q186
     have q188 := Tropic.X.NF.mul q7 q180 (Scale.R.val (Ray.tr Z)) q181 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q180 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q182) q187 (@Eq.refl (Hy ℝ) q181) (Tropic.X.NF.atom q7 q180) (Tropic.X.NF.atom q7 (Scale.R.val (Ray.tr Z))) q185
     have q189 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q190 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q30 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q191 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q190
     have q192 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q191
     have q193 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q189 q192
     let q194 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q186
     let q195 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q194 q191
     have q196 := Tropic.X.NF.sub q7 q30 q181 q91 q191 q187 q195 (Tropic.Op.subRow q7 q30 q181) (Tropic.X.NF.atom q7 q30) q188 q193
     have q200 := fun (q198 : Tropic.Cmp q7 q19 q13 q91) => Iff.mp (@Iff.refl _) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q198)
     have q209 := @avgWind _ qi1 _ _ _ qi2 qi3 qi4 _ pos _ _ _ _ h l n z plus
     have q211 := fun (q208 : Tropic.Cmp q7 q29 q13 q93) => Iff.mp (@Iff.refl _) q209 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q208)
     have q213 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q132)
     have q216 := fun (q214 : Tropic.Good q7 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q214)
     have q224 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q154 _ q22 (Tropic.Mag.rootMark q7 q154))
     have q225 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 9 q12 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) (@And.left _ _ (@QS_cmp _)) q144 q224
     have q233 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q154 _ q22 (Tropic.Mag.rootMark q7 q154))
     have q234 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q99 17 _ 17 rfl rfl) q233
     have q235 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q154 _ q132) _ q234
     let q239 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q100 q16) (Scale.v G)
     have q240 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q239)
     have q241 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 1 q17 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q18) q240
     have q242 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 1 q17 17 rfl rfl) q104 q14 _ q241 q105
     have q243 := Tropic.Mag.joinOut _ _ _ _ q242 (@Tropic.Mag.forceOut q7 q99 q239 q16 q13 _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q17 _ (Tropic.spot_intro q7 q99 1 q17 17 rfl rfl) q18 q14 _ q241 q105)
     have q244 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q239 _ _ (Tropic.Mag.rootMark q7 q239))
     have q245 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q123 q244) _ (@Tropic.Mag.weak q7 q99 q239 q100 q16 _ (Tropic.spot_intro q7 q99 7 q16 17 rfl rfl) _ _ q123 (Tropic.Step.cost_lb q7 q16) (Tropic.Step.cmp_z _ _ _ _ q122)
       (@Tropic.Mag.leftMark q7 q239 q100 q16 (@Tropic.Mag.leftMark q7 q239 _ _ (Tropic.Mag.rootMark q7 q239))))
     have q246 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q239 _ q132) _ q245
     have q249 := fun (q238 : ¬Tropic.Cmp q7 (Scale.v G) q16 q13) => have q247 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 7 q16 17 rfl rfl) q238 q14 _ q246 q127 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q243 q247) :)
     have q250 := Tropic.Op.impApp _ _ (@Scale.res_approx G q16) (Classical.byContradiction q249)
     have q251 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q13 q94) (@Iff.refl _) q250
     have q255 := fun (q237 : Tropic.Promo q7 true q16 q94) => have q252 := (Tropic.Step.cmp_link _ q100 _ _ (Tropic.Step.promo_cmp _ _ _ _ q237) (Tropic.Step.cmp_z _ _ _ _ q122) :); have q253 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q99 21 q94 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q251 q252 _ (@Tropic.Mag.plus q7 q99 q101 _ (@Tropic.Mag.strong q7 q99 q101 q22 q13 _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q16 _
       (Tropic.spot_intro q7 q99 7 q16 17 rfl rfl) q122 q14) _ (@Tropic.Mag.weak q7 q99 q101 q100 q16 _ (Tropic.spot_intro q7 q99 7 q16 17 rfl rfl) q94 _ (Tropic.spot_intro q7 q99 21 q94 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q237)
       (Tropic.Step.cmp_z _ _ _ _ q122) (@Tropic.Mag.leftMark q7 q101 q100 _ (Tropic.Mag.rootMark q7 q101)))) (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q253) :)
     let q256 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q29 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q257 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q258 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     let q259 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q258
     have q260 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q259
     have q261 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q257 q260
     have q262 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q16 q29) (Tropic.X.NF.atom q7 q16) (Tropic.X.NF.atom q7 q29) q261
     have q263 := Tropic.X.D.lack q7 q16 true q94 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q256) q259) q262 q255
     have q264 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q258 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q265 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
     have q266 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q257 q264 q265
     have q267 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q269 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q258)
     have q270 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q257 q269
     have q272 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q275 := fun (q236 : ¬Tropic.Promo q7 true q16 q29) => have q268 := (Tropic.X.D.lack q7 q16 true q29 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q256) (Tropic.X.NF.atom q7 q29) q236 :);
       have q271 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q268 q267) (Tropic.X.D.negate _ _ _ _ _ q263 q266) q270 :); have q273 := (Tropic.X.D.doneNeg _ _ _ _ _ q271 (Tropic.X.NF.atom q7 q16) q272 :);
       (@Iff.mp (0 < q16) (¬Tropic.Good q7 true true q16) (Tropic.Op.ltNot q7 q9 q16) (@And.left _ _ (@Q_large _)) q273 :)
     have q276 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q275)
     have q277 := Tropic.Step.cmp_link _ q100 _ _ q276 (Tropic.Step.cmp_z _ _ _ _ q122)
     have q278 := Tropic.spot_intro q7 q99 17 (Tropic.Step.cost q7 q29) 17 rfl rfl
     have q279 := Tropic.Mag.weak _ _ _ q100 _ _ (Tropic.spot_intro q7 q99 18 q29 17 rfl rfl) _ _ q278 (Tropic.Step.cost_lb q7 q29) q277 (Tropic.Mag.twoMark q7 q154)
     have q280 := Tropic.Mag.weak _ _ _ q100 _ _ (Tropic.spot_intro q7 q99 7 q16 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 18 q29 17 rfl rfl) q276 (Tropic.Step.cmp_z _ _ _ _ q122) (Tropic.Mag.twoMark q7 q154)
     have q281 := Tropic.Mag.plus _ _ _ _ q235 _ (Tropic.Mag.plus _ _ _ _ q279 _ q280)
     have q282 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 7 q16 17 rfl rfl) q122 q14 _ q281 (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true))
     let q285 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
     have q287 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q285
     let q288 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q19 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q289 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q288 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q290 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q289 q287
     have q291 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q12 q19) (Tropic.X.NF.atom q7 q12) (Tropic.X.NF.atom q7 q19) q290
     let q292 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q288) q285
     have q294 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q295 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q289 q294 q265
     have q296 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q288)
     have q297 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q294 q296
     have q303 := Tropic.Mag.ofUnit _ _ q101 _ (Tropic.Mag.negUnit _ _ _ q132)
     have q304 := Tropic.Mag.scaleLB _ _ q101 _ _ (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl)
     have q309 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q310 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q92 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
     have q311 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q310
     have q312 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q309 q311
     have q313 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q92 q30) (Tropic.X.NF.atom q7 q92) (Tropic.X.NF.atom q7 q30) q312
     have q315 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q194 q310
     have q316 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q317 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q316 q311
     have q318 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q317 q315
     let q319 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q175
     have q320 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q319 q310
     let q321 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q319 q310
     have q322 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) q194 q321
     have q323 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q320 q322
     have q325 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q321
     have q326 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q189 q325
     let q327 := q92 - Scale.R.val q2
     have q328 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q329 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q328 q311
     have q330 := Tropic.X.NF.sub _ q92 q28 q327 _ _ _ (Tropic.Op.subRow q7 q92 q28) (Tropic.X.NF.atom q7 q92) q177 q329
     have q331 := Tropic.X.NF.sub _ q327 q181 q26 _ _ _ (Tropic.Op.subRow q7 q327 q181) q330 q188 q326
     have q334 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q174
     have q335 := Tropic.X.NF.sub q7 q24 q9 q25 q174 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q174 (Tropic.Op.subRow q7 q24 q9) (Tropic.X.NF.atom q7 q24) (@Eq.refl (Hy ℝ) q9) q334
     have q349 := Tropic.Op.scaleMul q7 2 q22 q95 1 2 rfl (Tropic.Op.castRow q7 2)
     let q350 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q351 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q350
     have q352 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q351 rfl
     let q353 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q350
     let q354 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q350
     have q355 := Tropic.X.NF.scale q7 q22 q95 q353 q354 0 2 1 0 rfl q349 (Tropic.X.NF.atom q7 q22) q352
     have q356 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q357 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q354
     have q358 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q356 q357
     have q359 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q95 q96) q355 (Tropic.X.NF.atom q7 q96) q358
     have q360 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q7) q169
     have q361 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) q96 _ _ _ 1 q360
     have q362 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q361 rfl
     have q363 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q24 _ _ _ 1 q351
     have q364 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q363 rfl
     let q365 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q24 1 q350
     have q366 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q365) q319
     have q367 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q364 q362 q366
     have q368 := Tropic.X.NF.mul _ q24 _ q98 _ _ _ rfl (Tropic.X.NF.atom q7 q24) q359 q367
     have q371 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q100 q22) q16) (Scale.v G))
     have q372 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 1 q17 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.rightMark _ _ _ _ q371)
     have q373 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 1 q17 17 rfl rfl) q104 q14 _ q372 q105
     have q374 := Tropic.Mag.weak _ _ _ q100 _ _ (Tropic.spot_intro q7 q99 7 q16 17 rfl rfl) _ _ q123 (Tropic.Step.cost_lb q7 q16) (Tropic.Step.cmp_z _ _ _ _ q122) (@Tropic.Mag.leftMark q7 _ q100 q22 (@Tropic.Mag.leftMark q7 _ _ q16
       (@Tropic.Mag.leftMark q7 _ _ _ q371)))
     have q375 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q99 _ q16 _ q123 (@Tropic.Mag.rightMark q7 _ _ q16 (@Tropic.Mag.leftMark q7 _ _ _ q371))) _ q374
     have q376 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q99 _ _ q132) _ q375
     have q377 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 7 q16 17 rfl rfl) q122 q14 _ q376 q127
     have q378 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q373 q377) (@Tropic.Mag.forceOut q7 q99 _ q16 q13 _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q17 _ (Tropic.spot_intro q7 q99 1 q17 17 rfl rfl) q18 q14 _ q372 q105)
     have q379 := Tropic.Mag.marked _ _ _ _ _ q111 (@Tropic.Mag.rightMark q7 _ q100 q22 (@Tropic.Mag.leftMark q7 _ _ q16 (@Tropic.Mag.leftMark q7 _ _ _ q371)))
     have q380 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q99 _ _ q132) _ q379
     have q381 := Tropic.Mag.weak _ _ _ q100 _ _ (Tropic.spot_intro q7 q99 5 q22 17 rfl rfl) _ _ q111 (Tropic.Step.cost_lb q7 q22) (Tropic.Step.cmp_z _ _ _ _ q114) (@Tropic.Mag.leftMark q7 _ q100 q22 (@Tropic.Mag.leftMark q7 _ _ q16
       (@Tropic.Mag.leftMark q7 _ _ _ q371)))
     have q385 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q351 rfl
     have q387 := fun (q383 : ¬Tropic.Cmp q7 q100 q22 q95) => have q384 := (Tropic.X.D.small q7 false q22 false q95 q354 q355 q383 :); have q386 := (Tropic.X.D.donePos q7 false q22 q353 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q384 q385)
       (Tropic.X.NF.atom q7 q22) :); (Tropic.Step.cmp_z q7 q8 q22 q13 q114 q386 :)
     have q391 := fun (q382 : ¬Tropic.Cmp q7 q100 q95 q22) => have q388 := (Tropic.X.D.small q7 false q95 false q22 q353 (Tropic.X.NF.atom q7 q22) q382 :); have q389 := (Tropic.X.D.scale q7 false q95 false 2 0 q353 q354 q388 q352 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q387) (Tropic.Step.cmp_z _ _ _ _ q114) (Tropic.X.D.donePos q7 false q95 q354 q389 q355) :)
     have q392 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q387) (Tropic.Step.cmp_z _ _ _ _ q114)
     have q393 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 24 q95 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 5 q22 17 rfl rfl) (Classical.byContradiction q391) q392 (@Tropic.Mag.leftMark q7 _ q100 q22
       (@Tropic.Mag.leftMark q7 _ _ q16 (@Tropic.Mag.leftMark q7 _ _ _ q371)))
     have q394 := Tropic.Mag.plus _ _ _ _ q380 _ (Tropic.Mag.plus _ _ _ _ q381 _ q393)
     have q397 := fun (q370 : ¬Tropic.Cmp q7 (Scale.v G) q95 q13) => have q395 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 24 q95 17 rfl rfl) q370 q14 _ q394
       (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q378 q395) :)
     have q398 := Tropic.Op.impApp _ _ (@Scale.res_approx G q95) (Classical.byContradiction q397)
     have q399 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q13 q97) (@Iff.refl _) q398
     have q405 := Tropic.Mag.ofUnit _ _ q239 _ (Tropic.Mag.negUnit _ _ _ q132)
     have q406 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q239 _ _ (Tropic.Mag.rootMark q7 q239))
     have q408 := Tropic.Mag.strong _ _ q239 _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 7 q16 17 rfl rfl) q122 q14
     have q412 := XRTrop.val G (Ray.pair (X d (ipair live i) plus) Z)
     have q419 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q101)
     have q421 := Tropic.X.G.upper _ _ _ (XRTrop.val G (Scale.res G q12)) rfl
     have q433 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q365 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q434 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q365) q319 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q365) q176 (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) q433 q328 q265
     have q436 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q365
     have q437 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q436 (@Eq.refl Bool true)
     have q438 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q363 rfl
     have q439 := Tropic.X.NF.mul q7 q24 q22 q27 q174 q353 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q365) (@Eq.refl (Hy ℝ) q27) (Tropic.X.NF.atom q7 q24) (Tropic.X.NF.atom q7 q22) q438
     have q441 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q365 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q442 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) q176
     have q443 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q365) q176 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q365) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q7)) q176 q441 q442
     have q470 := fun (q1 : ¬AlmostEq (aim G) q3 q4) => have q167 := (fun (q166 : ¬Grow (aim G) 1 (q3 - q4)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q166) :); have q168 := (@Iff.mp _ (Tropic.Cmp q7 q19 q13 q26) (@RTrop.grow G _ _ _)
       (Classical.byContradiction q167) :); have q203 := (fun (q197 : Tropic.Cmp q7 q100 q26 q91) => have q201 := (Tropic.Step.cmp_link _ _ _ _ q197 (Tropic.Step.cmp_link _ _ _ _ q168 q14) :); have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q99 19 q91 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q200 q201 _ (@Tropic.Mag.plus q7 q99 q19 _ (@Tropic.Mag.weak q7 q99 q19 q19 q13 _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q26 _
       (@Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) q168 q14 (@Tropic.Mag.rootMark q7 q19)) _ (@Tropic.Mag.weak q7 q99 q19 q100 q26 _ (@Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) q91 _ (Tropic.spot_intro q7 q99 19 q91 17 rfl rfl) q197
       (Tropic.Step.cmp_link _ _ _ _ q168 q14) (@Tropic.Mag.twoMark q7 q19))) (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q202 :) :);
       have q204 := (Tropic.X.D.small q7 false q26 false q91 q195 q196 q203 :); have q308 := (fun (q205 : Tropic.Cmp q7 q100 q26 q93) => have q212 := (Tropic.Step.cmp_link _ _ _ _ q205 (Tropic.Step.cmp_link _ _ _ _ q168 q14) :);
       have q220 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 20 q93 17 rfl rfl) q205 (Tropic.Step.cmp_link _ _ _ _ q168 q14) (Tropic.Mag.twoMark q7 q29) :); have q222 := (fun
       (q207 : Tropic.Cmp q7 q100 q21 q13) => have q217 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q207 q216 (Tropic.Mag.twoMark q7 q29) :);
       have q218 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q213 _ q217) (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); have q219 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) q168 q14 q218 :); have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 20 q93 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q211 q212 _ (Tropic.Mag.plus _ _ _ _ q219 _ q220) (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q221 :) :); have q226 := (Tropic.Step.cmp_link _ q100 _ _
       (Tropic.Step.cost_ub _ _ q222) q216 :); have q231 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 20 q93 17 rfl rfl) q205 (Tropic.Step.cmp_link _ _ _ _ q168 q14)
       (Tropic.Mag.twoMark q7 q154) :); have q284 := (fun (q223 : Tropic.Cmp q7 q100 q19 q12) => have q227 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 4 q19 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 9 q12 17 rfl rfl) q223 q226
       (Tropic.Mag.twoMark q7 q154) :); have q228 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q99 q154 _ (@Tropic.Mag.ofUnit q7 q99 q154 _ (Tropic.Mag.negUnit _ _ _ q132)) _ (@Tropic.Mag.weak q7 q99 q154 q100 q21 _
       (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) q19 _ (@Tropic.spot_intro q7 q99 4 q19 17 rfl rfl) (Tropic.Step.cost_ub _ _ q222) q216 (Tropic.Mag.twoMark q7 q154))) _ (Tropic.Mag.plus _ _ _ _ q225 _ q227) :);
       have q229 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) _ q228 (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); have q230 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) q168 q14 q229 :); have q232 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 20 q93 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q211 q212 _ (Tropic.Mag.plus _ _ _ _ q230 _ q231) (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); have q283 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q159 q232) q282 :); (Tropic.Mag.finish _ _ q283 :) :); have q286 := (Tropic.X.D.small q7 false q19 false q12 q285 (Tropic.X.NF.atom q7 q12) q284 :); have q301 := (fun
       (q206 : ¬Tropic.Cmp q7 q100 q19 q20) => have q293 := (Tropic.X.D.small q7 false q19 true q20 q292 q291 q206 :); have q298 := (Tropic.X.D.plus _ _ _ _ _ _ q286 (Tropic.X.D.negate _ _ _ _ _ q293 q295) q297 :);
       have q299 := (Tropic.X.D.donePos _ _ _ _ q298 (Tropic.X.NF.atom q7 q19) :); (Tropic.Step.cmp_link _ q100 _ _ (Tropic.Step.cost_ub _ _ q222) q216 q299 :) :); have q302 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q301) q226 :); have q305 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q303 _ q304) _ (@Tropic.Mag.plus q7 q99 q101 _ (@Tropic.Mag.weak q7 q99 q101 q100 q21 _
       (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) q19 _ (Tropic.spot_intro q7 q99 4 q19 17 rfl rfl) (Tropic.Step.cost_ub _ _ q222) q216 (@Tropic.Mag.leftMark q7 q101 q100 _ (Tropic.Mag.rootMark q7 q101))) _
       (@Tropic.Mag.weak q7 q99 q101 q100 q19 _ (Tropic.spot_intro q7 q99 4 q19 17 rfl rfl) q20 _ (Tropic.spot_intro q7 q99 2 q20 17 rfl rfl) (Classical.byContradiction q301) q226 (@Tropic.Mag.leftMark q7 q101 q100 _
       (Tropic.Mag.rootMark q7 q101)))) :); have q306 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 2 q20 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q151 q302 _ q305 (@Tropic.checked q7 q99 _ 17 rfl
       (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q306) :) :); have q314 := (Tropic.X.D.small q7 false q26 false q93 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q190) q310) q313 q308 :); have q333 := (fun (q165 : ¬Tropic.Cmp q7 q100 q26 q28) => have q178 := (Tropic.X.D.small q7 false q26 true q28 q176 q177 q165 :); have q324 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q178 q179) (Tropic.X.D.plus _ _ _ _ _ _ q204 q314 q318) q323 :); (Tropic.Step.cmp_link _ _ _ _ q168 q14 (Tropic.X.D.donePos _ _ _ _ q324 q331) :) :); have q339 := (fun
       (q164 : ¬Tropic.Cmp q7 q100 q24 q25) => have q336 := (Tropic.X.D.small q7 false q24 false q25 q174 q335 q164 :); have q337 := (Tropic.X.D.donePos _ _ _ _ q336 (Tropic.X.NF.atom q7 q24) :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q333) (Tropic.Step.cmp_link _ _ _ _ q168 q14) (Tropic.Step.prod_right q7 q96 q24 q28 rfl q337) :) :); have q342 := (fun (q340 : Tropic.Good q7 false false q24) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q333) (Tropic.Step.cmp_link _ _ _ _ q168 q14) (Tropic.Step.prod_right q7 q96 q24 q28 rfl q340) :); have q343 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q339) q342 :);
       have q345 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 14 q24 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 12 q25 17 rfl rfl) (Classical.byContradiction q339) q342 (Tropic.Mag.twoMark q7 q154) :);
       have q346 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q99 q154 _ (@Tropic.Mag.ofMul q7 q99 q24 _ (@Tropic.spot_intro q7 q99 14 q24 17 rfl rfl) q22 _ (Tropic.spot_intro q7 q99 5 q22 17 rfl rfl) q27 _
       (@Tropic.spot_intro q7 q99 15 q27 17 rfl rfl) rfl (@Tropic.Step.prod_nz q7 q24 q22 q27 rfl q342 (Tropic.Step.cmp_z _ _ _ _ q114)))) _ q345 :); have q347 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q99 16 q28 17 rfl rfl) (Classical.byContradiction q333) (Tropic.Step.cmp_link _ _ _ _ q168 q14) (Tropic.Mag.twoMark q7 q154) :); have q401 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q333)
       (Tropic.Step.cmp_link _ _ _ _ q168 q14) :); have q413 := (Tropic.Mag.weak q7 q99 q239 (Scale.v G) q24 (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.spot_intro q7 q99 14 q24 17 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 17 0))
       (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) (Tropic.X.G.upper _ _ _ q412 (@Eq.refl Bool true)) q342 q240 :); have q427 := (Tropic.Mag.weak q7 q99 q101 (Scale.v G) q24 (Tropic.Pack.spot (Nat.pow 17 14))
       (Tropic.spot_intro q7 q99 14 q24 17 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) (Tropic.X.G.upper _ _ _ q412 (@Eq.refl Bool true)) q342 q102 :); have q432 := (fun
       (q369 : Tropic.Cmp q7 q100 q28 q98) => have q403 := (fun (q400 : Tropic.Good q7 false false q97) => Tropic.Step.cmp_link _ _ _ _ q369 q401 (Tropic.Step.prod_right q7 q24 q97 q98 rfl q400) :); have q415 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q7 q99 q239 _ (@Tropic.Mag.ofMul q7 q99 q24 _ (Tropic.spot_intro q7 q99 14 q24 17 rfl rfl) q97 _ (Tropic.spot_intro q7 q99 22 q97 17 rfl rfl) q98 _ (@Tropic.spot_intro q7 q99 23 q98 17 rfl rfl) rfl
       (@Tropic.Step.cmp_link q7 q100 q28 q98 q369 q401))) _ (@Tropic.Mag.plus q7 q99 q239 _ (@Tropic.Mag.weak q7 q99 q239 q100 q26 _ (Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) q28 _ (Tropic.spot_intro q7 q99 16 q28 17 rfl rfl)
       (Classical.byContradiction q333) (Tropic.Step.cmp_link _ _ _ _ q168 q14) q406) _ (@Tropic.Mag.weak q7 q99 q239 q100 q28 _ (Tropic.spot_intro q7 q99 16 q28 17 rfl rfl) q98 _
       (@Tropic.spot_intro q7 q99 23 q98 17 rfl rfl) q369 q401 q406)) :); have q418 := (fun (q404 : Tropic.Cmp q7 q100 q21 q13) => have q407 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q404 q216 q406 :); have q409 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q407 _ q408) _ q245 :); have q410 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) _ q409 (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); have q411 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) q168 q14 q410 :); have q414 := (Tropic.Mag.plus _ _ _ _ q405 _ (Tropic.Mag.plus _ _ _ _ q411 _ q413) :); have q416 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q7 q99 22 q97 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q399 q403 _ (Tropic.Mag.plus _ _ _ _ q414 _ q415) (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q243 q416) :) :); have q420 := (Tropic.Mag.weak q7 q99 q101 q100 q21 (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 17 4))
       (Tropic.spot_intro q7 q99 4 q19 17 rfl rfl) (Tropic.Step.cost_ub _ _ q418) q216 q419 :); have q422 := (Tropic.Step.cmp_link _ q100 _ _ (Tropic.Step.cost_ub _ _ q418) q216 :); have q423 := (Tropic.Mag.weak q7 q99 q101 (Scale.v G) q19
       (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q7 q99 4 q19 17 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q421 q422 q102 :); have q424 := (Tropic.Mag.plus _ _ _ _ q303 _
       (Tropic.Mag.plus _ _ _ _ q420 _ q423) :); have q425 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) _ q424 (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :);
       have q426 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) q168 q14 q425 :); have q428 := (Tropic.Mag.plus _ _ _ _ q303 _
       (Tropic.Mag.plus _ _ _ _ q426 _ q427) :); have q429 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q99 q101 _ (@Tropic.Mag.ofMul q7 q99 q24 _ (Tropic.spot_intro q7 q99 14 q24 17 rfl rfl) q97 _
       (Tropic.spot_intro q7 q99 22 q97 17 rfl rfl) q98 _ (@Tropic.spot_intro q7 q99 23 q98 17 rfl rfl) rfl (@Tropic.Step.cmp_link q7 q100 q28 q98 q369 q401))) _ (@Tropic.Mag.plus q7 q99 q101 _ (@Tropic.Mag.weak q7 q99 q101 q100 q26 _
       (Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) q28 _ (Tropic.spot_intro q7 q99 16 q28 17 rfl rfl) (Classical.byContradiction q333) (Tropic.Step.cmp_link _ _ _ _ q168 q14) q419) _ (@Tropic.Mag.weak q7 q99 q101 q100 q28 _
       (Tropic.spot_intro q7 q99 16 q28 17 rfl rfl) q98 _ (@Tropic.spot_intro q7 q99 23 q98 17 rfl rfl) q369 q401 q419)) :); have q430 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 22 q97 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q399 q403 _ (Tropic.Mag.plus _ _ _ _ q428 _ q429) (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q430) :) :);
       have q435 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q368 q432) q434 :); have q446 := (fun (q348 : ¬Tropic.Cmp q7 q100 q28 q27) => have q440 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
       (Tropic.X.D.small _ false _ false _ _ q439 q348) q437 :); have q444 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q435 q440 q443) q177 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q333)
       (Tropic.Step.cmp_link _ _ _ _ q168 q14) q444 :) :); have q447 := (Tropic.Mag.weak q7 q99 q154 q100 q28 (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.spot_intro q7 q99 16 q28 17 rfl rfl) q27 (Tropic.Pack.spot (Nat.pow 17 15))
       (Tropic.spot_intro q7 q99 15 q27 17 rfl rfl) (Classical.byContradiction q446) q401 (Tropic.Mag.twoMark q7 q154) :); have q448 := (Tropic.Mag.plus _ _ _ _ q346 _ (Tropic.Mag.plus _ _ _ _ q347 _ q447) :); have q452 := (fun
       (q153 : Tropic.Cmp q7 q100 q21 q13) => have q344 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) q168 q14 (@Tropic.Mag.forceMark q7 q99 q154 q19 _
       (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) _ (@Tropic.Mag.plus q7 q99 q154 _ (@Tropic.Mag.ofUnit q7 q99 q154 _ (Tropic.Mag.negUnit _ _ _ q132)) _ (@Tropic.Mag.weak q7 q99 q154 q100 q21 _
       (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) q13 _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q153 q216 (Tropic.Mag.twoMark q7 q154))) (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true))) :); have q449 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q344 _ q157) _ q448 :); have q450 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 12 q25 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q163 q343 _ q449
       (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); have q451 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q159 q450) q282 :); (Tropic.Mag.finish _ _ q451 :) :); have q460 := (fun
       (q453 : Tropic.Cmp q7 q100 q19 q12) => have q454 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q99 q154 _ (@Tropic.Mag.ofUnit q7 q99 q154 _ (Tropic.Mag.negUnit _ _ _ q132)) _ (@Tropic.Mag.weak q7 q99 q154 q100 q21 _
       (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) q19 _ (Tropic.spot_intro q7 q99 4 q19 17 rfl rfl) (Tropic.Step.cost_ub _ _ q452) q216 (Tropic.Mag.twoMark q7 q154))) _ (@Tropic.Mag.plus q7 q99 q154 _ q225 _
       (@Tropic.Mag.weak q7 q99 q154 q100 q19 _ (Tropic.spot_intro q7 q99 4 q19 17 rfl rfl) q12 _ (Tropic.spot_intro q7 q99 9 q12 17 rfl rfl) q453 (@Tropic.Step.cmp_link q7 q100 q21 q19 (Tropic.Step.cost_ub _ _ q452) q216)
       (Tropic.Mag.twoMark q7 q154))) :); have q455 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) _ q454 (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); have q456 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 13 q26 17 rfl rfl) q168 q14 q455 :); have q457 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q456 _ q157) _ q448 :);
       have q458 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 12 q25 17 rfl rfl) _ _ (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q163 q343 _ q457 (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :);
       have q459 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q159 q458) q282 :); (Tropic.Mag.finish _ _ q459 :) :); have q461 := (Tropic.X.D.small q7 false q19 false q12 q285 (Tropic.X.NF.atom q7 q12) q460 :);
       have q465 := (fun (q152 : ¬Tropic.Cmp q7 q100 q19 q20) => have q462 := (Tropic.X.D.plus _ _ _ _ _ _ q461 (@Tropic.X.D.negate q7 _ q19 q292 _ (@Tropic.X.D.small q7 _ q19 _ q20 q292 q291 q152) q295) q297 :);
       have q463 := (Tropic.X.D.donePos _ _ _ _ q462 (Tropic.X.NF.atom q7 q19) :); (Tropic.Step.cmp_link _ q100 _ _ (Tropic.Step.cost_ub _ _ q452) q216 q463 :) :); have q466 := (Tropic.Step.cmp_link _ q100 _ _
       (Tropic.Step.cost_ub _ _ q452) q216 :); have q467 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q465) q466 :); have q468 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q99 2 q20 17 rfl rfl) _ _
       (Tropic.spot_intro q7 q99 0 q13 17 rfl rfl) q151 q467 _ (@Tropic.Mag.plus q7 q99 q101 _ (Tropic.Mag.plus _ _ _ _ q303 _ q304) _ (@Tropic.Mag.plus q7 q99 q101 _ (@Tropic.Mag.weak q7 q99 q101 q100 q21 _
       (Tropic.spot_intro q7 q99 3 q21 17 rfl rfl) q19 _ (Tropic.spot_intro q7 q99 4 q19 17 rfl rfl) (Tropic.Step.cost_ub _ _ q452) q216 q419) _ (@Tropic.Mag.weak q7 q99 q101 q100 q19 _ (Tropic.spot_intro q7 q99 4 q19 17 rfl rfl) q20 _
       (Tropic.spot_intro q7 q99 2 q20 17 rfl rfl) (Classical.byContradiction q465) q466 q419))) (@Tropic.checked q7 q99 _ 17 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q468) :)
     exact Classical.byContradiction q470)
  have op := d.tap_flip (ipair live i) plus h.cal
  rw [rev_plus] at op
  unfold sqTap; rcases signs s with rfl|rfl <;>
    (first
     | (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        let q2 := sign plus
        let q4 : (NSA.Obj.El (fixed ℝ)) := -1
        have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
        let q10 := Q 510000000
        let q11 := Tropic.Step.zero q9
        have q13 := fun (q7 : Tropic.Good q9 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 q11 q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q10 true q7)
        let q14 := Tropic.Step.one q9
        have q15 := Tropic.Step.cmp_link q9 (Scale.v G) q10 q14 (@tall _ qi1) q13
        let q17 : (Tropic.Basis q9) := { base := 7, env := Tropic.fork q9 0 (fun h => q14) (Tropic.fork q9 1 (fun h => q4) fun h => q11) }
        have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 1 q4 7 rfl rfl) _ _ (Tropic.spot_intro q9 q17 0 q14 7 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q11 7 rfl rfl) (Tropic.Op.negRow q9 q14)
        have q19 := Tropic.Lin.ofZero q9 q17 false q4 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
          (Tropic.Lin.rzNeg _ _ _ q18)
        have q20 := Tropic.Lin.ofGood q9 q17 false q4 true q11 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q9 q17 2 q11 7 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
        have q27 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
        have q29 := fun (q6 : ¬Scale.Mod G q4) => have q25 := (fun (q16 : ¬Tropic.Cmp q9 (Tropic.Step.two q9) q4 q14) => have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 0 q14 7 rfl rfl) q16 :);
          have q22 := (Tropic.Lin.plus q9 q17 false q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q20 (Tropic.Pack.spot (Nat.pow 7 0)) q21 :); have q23 := (Tropic.Lin.plus q9 q17 false q4 (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q19 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot
          (Nat.pow 7 0))) q22 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q9 _ 1 q4 7 rfl rfl) _ q23 0 (@Tropic.checked q9 q17 _ 7 rfl rfl) (Tropic.Step.cmp_z q9 (Scale.v G) q4 q14 q6) :) :);
          have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q4 7 rfl rfl) _ _ (Tropic.spot_intro q9 q17 0 q14 7 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z q9 (Scale.v G) q4 q14 q6) (Tropic.Mag.twoMark q9
          (Scale.v G)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q14 7 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q4 7 rfl rfl) q6 q15 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
        have q31 := fun (q3 : ¬plus = plus) => have q5 := (@if_neg _ (LinearOrder.toDecidableEq plus plus) q3 (NSA.Obj.El (fixed ℝ)) 1 q4 :); (Eq.mpr (id (@congrArg _ Prop _ _ (Scale.Mod G) q5)) (Classical.byContradiction q29) :)
        let q35 : (Tropic.Basis q9) := { base := 3, env := fun h => q14 }
        have q37 := fun (q34 : ¬Scale.Mod G 1) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q35 0 q14 3 rfl rfl) _ _ (Tropic.spot_intro q9 q35 0 q14 3 rfl rfl) q34 q15 _ (Tropic.Mag.zero q9 q35 (Scale.v G))
          (@Tropic.checked q9 q35 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :)
        have q39 := fun (q32 : plus = plus) => have q33 := (@if_pos _ (LinearOrder.toDecidableEq plus plus) q32 (NSA.Obj.El (fixed ℝ)) 1 q4 :); (Eq.mpr (id (@congrArg _ Prop _ _ (Scale.Mod G) q33)) (Classical.byContradiction q37) :)
        have q40 := @Decidable.casesOn (plus = plus) (fun (x : Decidable (plus = plus)) => @Scale.Mod G (@ite (NSA.Obj.El (fixed ℝ)) (plus = plus) (LinearOrder.toDecidableEq plus plus) 1 q4)) (LinearOrder.toDecidableEq plus plus) q31 q39
        have q41 := @id (Scale.Mod G q2) q40
        let q42 := Scale.res' G q2 q41
        let q43 := tap d (ipair live i) plus Z
        let q44 := q42 * q43
        let q45 := Scale.res G f.val * Ray.tr Z
        have q46 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509000000 rfl
        let q47 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
        let q48 := Q 503000000
        let q49 := Q 509000000
        let q50 := Tropic.Step.one q47
        have q51 := @Iff.mp _ (¬Tropic.Cmp q47 q48 q49 q50) (@Iff.refl _) (Q_gap q46)
        have q52 := Tropic.Step.cmp_link q47 (Scale.v polish) q49 q50 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q51)
        have q53 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
        have q54 := @Iff.mp _ (¬Tropic.Cmp q47 q49 q10 q50) (@Iff.refl _) (Q_gap q53)
        let q55 := Scale.v accuracy
        let q56 := Scale.R.val (Scale.res G q55)
        let q57 := Tropic.Step.cost q47 q56
        let q58 := Scale.R.val (Scale.res G q2)
        let q59 := q2 - q58
        let q60 := Scale.R.val q44 - Scale.R.val q45
        let q61 := Scale.R.val q43
        let q62 := Tropic.Op.mul q47 q61 q59
        let q63 := Tropic.Step.cost q47 q55
        let q64 := q55 - q56
        let q65 := q61 - Scale.R.val q45
        let q66 : (Tropic.Basis q47) := { base := 13, env := Tropic.fork q47 7 (Tropic.fork q47 3 (Tropic.fork q47 1 (Tropic.fork q47 0 (fun h => q57) fun h => q50) (Tropic.fork q47 2 (fun h => q56) fun h => q10)) (Tropic.fork q47 5
                                            (Tropic.fork q47 4 (fun h => q59) fun h => q60) (Tropic.fork q47 6 (fun h => q61) fun h => q62))) (Tropic.fork q47 11 (Tropic.fork q47 9 (Tropic.fork q47 8 (fun h => q63) fun h => q55)
          (Tropic.fork q47 10 (fun h => q48) fun h => q64)) (Tropic.fork q47 13 (Tropic.fork q47 12 (fun h => q49) fun h => Tropic.Step.cost q47 q49) (Tropic.fork q47 14 (fun h => q2) fun h => q65))) }
        let q67 := Tropic.Step.two q47
        let q68 := Tropic.Mag.join q47 q67 (Scale.v G)
        have q69 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q47 q68)
        have q70 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q66 3 q10 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q54) q69
        have q71 := @Iff.mp _ (¬Tropic.Cmp q47 q67 q10 q50) (@Iff.refl _) (@And.right _ _ (@Q_large _))
        have q72 := Tropic.checked q47 q66 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 13 3))))) 13 rfl rfl
        have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 3 q10 13 rfl rfl) q71 q52 _ q70 q72
        have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q81 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))
        have q82 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q81)
        have q83 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q80 q82
        have q84 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q47 q2 q50) (Tropic.X.NF.atom q47 q2) (Tropic.X.NF.one q47) q83
        let q85 := Tropic.Op.sub q47 q2 q50
        have q86 := @Iff.mp (q2 = 1) (Tropic.Good q47 false false q85) (Tropic.Op.eqSub q47 q2 q50) sign_plus
        have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q88 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47))
        have q89 := @Cash.Proof.both _ (Tropic.X.NF.setup q47) _ _ _ _ _ _ _ q80 q87 q88
        have q90 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false q2 true _ _ q84 q86) q89
        have q91 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q81)
        have q92 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q80 q91
        have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q96 := fun (q74 : ¬Tropic.Cmp q47 (Scale.v G) q2 q50) => have q77 := (fun (q75 : Tropic.Cmp q47 q67 q2 q50) => have q76 := (Tropic.Mag.joinOut _ _ _ _ q73 (@Tropic.Mag.forceOut q47 q66 q68 _ q50 _
          (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) q2 _ (@Tropic.spot_intro q47 q66 14 q2 13 rfl rfl) q74 q52 _ (@Tropic.Mag.weak q47 q66 q68 q67 q2 _ (@Tropic.spot_intro q47 q66 14 q2 13 rfl rfl) q50 _
          (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) q75 (@Tropic.Step.cmp_z q47 _ q2 q50 q74) (@Tropic.Mag.leftMark q47 q68 q67 _ (Tropic.Mag.rootMark q47 q68))) (@Tropic.checked q47 q66 _ 13 rfl rfl)) :);
          (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.X.D.small _ false _ true q50 _ (Tropic.X.NF.one q47) q77 :); have q93 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q78 q79) q90 q92 :);
          have q95 := (Tropic.X.D.doneNeg _ _ _ _ _ q93 (Tropic.X.NF.atom q47 q2) q94 :); (Tropic.Step.cmp_z _ _ _ _ q74 q95 :)
        have q97 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q96)
        have q98 := @Iff.mp _ (¬Tropic.Cmp q47 (Scale.v G) q50 q59) (@Iff.refl _) q97
        let q104 := Scale.R.val (Scale.res G f.val)
        let q105 := q104 * Scale.R.val (Ray.tr Z)
        let q106 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) (Scale.R.val (Ray.tr Z)) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))
        have q107 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q47) q106
        have q108 := @Cash.Proof.preL _ (Tropic.X.NF.setup q47) q104 _ _ _ 1 q107
        have q109 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q47) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 rfl
        let q110 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q104 1 q106
        let q111 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q110
        have q112 := Tropic.X.NF.mul q47 q104 (Scale.R.val (Ray.tr Z)) q105 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q104 1 (@Cash.Proof.eps (Hy ℝ)
          (Tropic.X.NF.setup q47)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q106) q111 (@Eq.refl (Hy ℝ) q105) (Tropic.X.NF.atom q47 q104) (Tropic.X.NF.atom q47 (Scale.R.val (Ray.tr Z))) q109
        have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q110 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q114 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q61 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))
        let q115 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q114
        have q116 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) q115
        have q117 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q113 q116
        let q118 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q110
        let q119 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q118 q115
        have q120 := Tropic.X.NF.sub q47 q61 q105 q65 q115 q111 q119 (Tropic.Op.subRow q47 q61 q105) (Tropic.X.NF.atom q47 q61) q112 q117
        have q124 := fun (q122 : Tropic.Good q47 false false q48) => @Iff.mp (0 < q48) (¬Tropic.Good q47 true true q48) (Tropic.Op.ltNot q47 (Tropic.Step.zero q47) q48) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q47 q48 true q122)
        have q127 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl)
        have q128 := Tropic.Mag.ofUnit _ _ q67 _ (Tropic.Mag.negUnit _ _ _ q127)
        have q131 := fun (q129 : Tropic.Good q47 false false q63) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q129)
        have q135 := @Iff.mp _ (¬Tropic.Cmp q47 q67 q48 q50) (@Iff.refl _) (@And.right _ _ (@Q_large _))
        have q136 := Tropic.checked q47 q66 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 13 10))))) 13 rfl rfl
        have q138 := fun (q126 : Tropic.Cmp q47 q67 q63 q50) => have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q66 8 q63 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) q126 q131
          (Tropic.Mag.rootMark q47 q67) :); have q133 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q66 8 q63 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q128 _ q132) (@Tropic.checked q47 q66 _ 13 rfl rfl) :);
          have q134 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q66 10 q48 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) q124 q133 :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
          (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 10 q48 13 rfl rfl) q135 q52 _ q134 q136 :); (Tropic.Mag.finish _ _ q137 :)
        have q141 := Tropic.Mag.rootMark q47 (Tropic.Mag.join q47 (Tropic.Mag.join q47 (Tropic.Mag.join q47 q67 q48) q49) (Scale.v G))
        have q142 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q66 3 q10 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q54) (Tropic.Mag.rightMark _ _ _ _ q141)
        have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 3 q10 13 rfl rfl) q71 q52 _ q142 q72
        have q144 := Tropic.spot_intro q47 q66 13 (Tropic.Step.cost q47 q49) 13 rfl rfl
        have q145 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q47 _ _ q49 (@Tropic.Mag.leftMark q47 _ _ _ q141))
        have q146 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q47 q66 12 q49 13 rfl rfl) _ _ q144 (Tropic.Step.cost_lb q47 q49) (Tropic.Step.cmp_z _ _ _ _ q51) q145
        have q147 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q47 q66 _ q49 _ (@Tropic.spot_intro q47 q66 13 _ 13 rfl rfl) (@Tropic.Mag.rightMark q47 _ _ q49 (@Tropic.Mag.leftMark q47 _ _ _ q141))) _ q146
        have q148 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q47 q66 _ _ q127) _ q147
        have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 12 q49 13 rfl rfl) q51 q52 _ q148 (@Tropic.checked q47 q66 _ 13 rfl rfl)
        have q150 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q143 q149) (@Tropic.Mag.forceOut q47 q66 _ q49 q50 _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) q10 _
          (Tropic.spot_intro q47 q66 3 q10 13 rfl rfl) q54 q52 _ q142 q72)
        have q151 := Tropic.Step.cmp_link _ q67 _ _ (Tropic.Step.cost_ub _ _ q138) q131
        have q152 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q66 9 q55 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) q151 (@Tropic.Mag.rightMark q47 _ q67 q48
          (@Tropic.Mag.leftMark q47 _ _ q49 (@Tropic.Mag.leftMark q47 _ _ _ q141)))
        have q155 := fun (q140 : ¬Tropic.Cmp q47 (Scale.v G) q55 q50) => have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 9 q55 13 rfl rfl) q140 q52 _ q152
          (@Tropic.checked q47 q66 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q150 q153) :)
        have q156 := Tropic.Op.impApp _ _ (@Scale.res_approx G q55) (Classical.byContradiction q155)
        have q157 := @Iff.mp _ (¬Tropic.Cmp q47 (Scale.v G) q50 q64) (@Iff.refl _) q156
        have q158 := Tropic.Mag.ofUnit _ _ q68 _ (Tropic.Mag.negUnit _ _ _ q127)
        have q159 := Tropic.Mag.scaleLB _ _ q68 _ _ (Tropic.spot_intro q47 q66 8 q63 13 rfl rfl)
        have q163 := fun (q139 : Tropic.Cmp q47 q67 q55 q64) => have q160 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q158 _ q159) _ (@Tropic.Mag.plus q47 q66 q68 _ (@Tropic.Mag.weak q47 q66 q68 q67 q63 _
          (Tropic.spot_intro q47 q66 8 q63 13 rfl rfl) q55 _ (Tropic.spot_intro q47 q66 9 q55 13 rfl rfl) (Tropic.Step.cost_ub _ _ q138) q131 (@Tropic.Mag.leftMark q47 q68 q67 _ (Tropic.Mag.rootMark q47 q68))) _
          (@Tropic.Mag.weak q47 q66 q68 q67 q55 _ (Tropic.spot_intro q47 q66 9 q55 13 rfl rfl) q64 _ (Tropic.spot_intro q47 q66 11 q64 13 rfl rfl) q139 q151 (@Tropic.Mag.leftMark q47 q68 q67 _ (Tropic.Mag.rootMark q47 q68)))) :);
          have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q66 11 q64 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) q157 (Tropic.Step.cmp_link _ _ _ _ q139 q151) _ q160
          (@Tropic.checked q47 q66 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q161) :)
        let q164 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q56 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))
        have q165 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q166 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q55 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47)))
        have q167 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q47) q166
        have q168 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q165 q167
        have q169 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q47 q55 q56) (Tropic.X.NF.atom q47 q55) (Tropic.X.NF.atom q47 q56) q168
        let q170 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q164
        have q171 := Tropic.X.D.small q47 false q55 false q64 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q166 q170) q169 q163
        let q172 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q164
        have q174 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q175 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q47) q166 q170 q172 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) q166 q174 q167
        have q178 := fun (q125 : ¬Tropic.Cmp q47 q67 q55 q56) => have q173 := (Tropic.X.D.small q47 false q55 false q56 q172 (Tropic.X.NF.atom q47 q56) q125 :); have q176 := (Tropic.X.D.donePos _ _ _ _
          (Tropic.X.D.plus _ _ _ _ _ _ q173 q171 q175) (Tropic.X.NF.atom q47 q55) :); (Tropic.Step.cmp_link _ q67 _ _ (Tropic.Step.cost_ub _ _ q138) q131 q176 :)
        have q179 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q178) q151
        have q180 := Tropic.Mag.rootMark q47 (Tropic.Mag.join q47 q67 q56)
        have q181 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q47 q66 2 q56 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 0 q57 13 rfl rfl) (Tropic.Step.cost_lb q47 q56) q179 (Tropic.Mag.leftMark _ _ _ _ q180)
        have q182 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q47 q66 _ q56 _ (@Tropic.spot_intro q47 q66 0 q57 13 rfl rfl) (@Tropic.Mag.rightMark q47 _ q67 q56 (@Tropic.Mag.rootMark q47 _))) _ q181
        have q183 := Tropic.Mag.plus _ _ _ _ q182 _ (@Tropic.Mag.plus q47 q66 _ _ (@Tropic.Mag.weak q47 q66 _ q67 q63 _ (Tropic.spot_intro q47 q66 8 q63 13 rfl rfl) q55 _ (Tropic.spot_intro q47 q66 9 q55 13 rfl rfl)
          (Tropic.Step.cost_ub _ _ q138) q131 (Tropic.Mag.leftMark _ _ _ _ q180)) _ (@Tropic.Mag.weak q47 q66 _ q67 q55 _ (Tropic.spot_intro q47 q66 9 q55 13 rfl rfl) q56 _ (Tropic.spot_intro q47 q66 2 q56 13 rfl rfl)
          (Classical.byContradiction q178) q151 (Tropic.Mag.leftMark _ _ _ _ q180)))
        have q184 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q66 8 q63 13 rfl rfl) _ q183 (@Tropic.checked q47 q66 _ 13 rfl rfl)
        have q185 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q66 10 q48 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) q124 q184
        have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 10 q48 13 rfl rfl) q135 q52 _ q185 q136
        have q189 := fun (q187 : Tropic.Cmp q47 q56 q50 q65) => Iff.mp (@Iff.refl _) u (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q187)
        have q195 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q47) q81
        have q196 := @Cash.Proof.preL _ (Tropic.X.NF.setup q47) q61 _ _ _ 1 q195
        have q197 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q47) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q196 rfl
        have q198 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q47) q114
        have q199 := @Cash.Proof.preR _ (Tropic.X.NF.setup q47) q58 _ _ _ 1 q198
        have q200 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q47) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q199 rfl
        let q201 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q61 1 q81
        let q202 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q201
        let q203 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q58 1 q114
        let q204 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q203
        have q205 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q47) q202 q204
        have q206 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q47) _ _ _ _ _ _ q197 q200 q205
        have q207 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q58 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q208 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q81)
        have q209 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q207 q208
        have q210 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q47 q2 q58) (Tropic.X.NF.atom q47 q2) (Tropic.X.NF.atom q47 q58) q209
        have q211 := Tropic.X.NF.mul _ q61 q59 q62 _ _ _ (@Eq.refl (Hy ℝ) q62) (Tropic.X.NF.atom q47 q61) q210 q206
        have q212 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q201 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q213 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q203 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q214 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q201
        let q215 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q203
        have q216 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q47) q202 q204 q214 q215 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) (@Cash.Proof.z (Hy ℝ)
          (Tropic.X.NF.setup q47)) q212 q213 q88
        let q218 := Tropic.Op.mul q47 q61 q85
        have q219 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q47) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q198 rfl
        let q220 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q114
        have q221 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q47) q220 q202
        have q222 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q47) _ _ _ _ _ _ q219 q197 q221
        have q223 := Tropic.X.NF.mul _ q61 _ q218 _ _ _ (@Eq.refl (Hy ℝ) q218) (Tropic.X.NF.atom q47 q61) q84 q222
        have q224 := Tropic.X.D.good _ false q60 false _ _ q223 (Tropic.Step.prod_right _ q61 _ q218 rfl q86)
        have q225 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q201 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q226 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) q215
        have q227 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q47) q214 q215 q202 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) q215 q225 q226
        have q228 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q47) q215 q220
        have q229 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q47) q202 q220 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q214 q215) q215 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q215 q220) q227 q228
        have q230 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q231 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q47) q118
        have q232 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q230 q231
        have q233 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q47) q215 q118
        have q234 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q47) q215 q220 q119 q118 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q215 q118) q232 q233
        let q236 := Scale.R.val q42 * q61
        have q237 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q47) q114
        have q238 := @Cash.Proof.preL _ (Tropic.X.NF.setup q47) q58 _ _ _ 1 q237
        have q239 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q47) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 rfl
        have q240 := Tropic.X.NF.mul q47 q58 q61 q236 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q58 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47)))) q115 q215 (@Eq.refl
          (Hy ℝ) q236) (Tropic.X.NF.atom q47 q58) (Tropic.X.NF.atom q47 q61) q239
        have q241 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q47) q215
        have q242 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q113 q241
        have q243 := Tropic.X.NF.sub _ q236 q105 q60 _ _ _ (@Tropic.Op.subRow q47 _ q105) q240 q112 q242
        have q251 := fun (q249 : Tropic.Good q47 false false q57) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q249)
        have q255 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q47 q66 2 q56 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 0 q57 13 rfl rfl) (Tropic.Step.cost_lb q47 q56) q179 (Tropic.Mag.rootMark q47 q67)
        have q260 := fun (q248 : Tropic.Cmp q47 q67 q57 q50) => have q252 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q66 0 q57 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) q248 q251
          (Tropic.Mag.rootMark q47 q67) :); have q253 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q66 0 q57 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q128 _ q252) (@Tropic.checked q47 q66 _ 13 rfl rfl) :);
          have q254 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q47 q66 0 q57 13 rfl rfl) q253 :); have q256 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q254 _ q255) _ (@Tropic.Mag.plus q47 q66 q67 _
          (@Tropic.Mag.weak q47 q66 q67 q67 q63 _ (Tropic.spot_intro q47 q66 8 q63 13 rfl rfl) q55 _ (Tropic.spot_intro q47 q66 9 q55 13 rfl rfl) (Tropic.Step.cost_ub _ _ q138) q131 (Tropic.Mag.rootMark q47 q67)) _
          (@Tropic.Mag.weak q47 q66 q67 q67 q55 _ (Tropic.spot_intro q47 q66 9 q55 13 rfl rfl) q56 _ (Tropic.spot_intro q47 q66 2 q56 13 rfl rfl) (Classical.byContradiction q178) q151 (Tropic.Mag.rootMark q47 q67))) :);
          have q257 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q66 8 q63 13 rfl rfl) _ q256 (@Tropic.checked q47 q66 _ 13 rfl rfl) :); have q258 := (Tropic.Mag.weak _ _ _ _ _ _
          (Tropic.spot_intro q47 q66 10 q48 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) q124 q257 :); have q259 := (Tropic.Mag.forceOut _ _ _ _ _ _
          (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 10 q48 13 rfl rfl) q135 q52 _ q258 q136 :); (Tropic.Mag.finish _ _ q259 :)
        have q261 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q47 q68)
        have q262 := Tropic.Mag.weak _ _ _ q67 _ _ (Tropic.spot_intro q47 q66 0 q57 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 2 q56 13 rfl rfl) (Tropic.Step.cost_ub _ _ q260) q251 q261
        have q263 := Tropic.X.G.upper _ _ _ (XRTrop.val G (Scale.res G q55)) rfl
        have q264 := Tropic.Mag.weak q47 q66 q68 (Scale.v G) q56 (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q47 q66 2 q56 13 rfl rfl) q50 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) q263 q179 q69
        have q265 := Tropic.Mag.plus _ _ _ _ q158 _ (Tropic.Mag.plus _ _ _ _ q262 _ q264)
        have q266 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q66 0 q57 13 rfl rfl) _ q265 (@Tropic.checked q47 q66 _ 13 rfl rfl)
        have q277 := fun (q1 : ¬AlmostEq (aim G) q44 q45) => have q102 := (fun (q101 : ¬Grow (aim G) 1 (q44 - q45)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q101) :); have q103 := (@Iff.mp _ (Tropic.Cmp q47 q56 q50 q60) (@RTrop.grow G _ _ _)
          (Classical.byContradiction q102) :); have q193 := (fun (q121 : Tropic.Cmp q47 q67 q60 q65) => have q190 := (Tropic.Step.cmp_link _ _ _ _ q121 (Tropic.Step.cmp_link _ _ _ _ q103 q52) :);
          have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q66 15 q65 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) q189 q190 _ (@Tropic.Mag.plus q47 q66 _ _ (@Tropic.Mag.weak q47 q66 _ q56 q50 _
          (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) q60 _ (@Tropic.spot_intro q47 q66 5 q60 13 rfl rfl) q103 q52 (@Tropic.Mag.rightMark q47 _ q67 q56 q180)) _ (@Tropic.Mag.weak q47 q66 _ q67 q60 _
          (@Tropic.spot_intro q47 q66 5 q60 13 rfl rfl) q65 _ (Tropic.spot_intro q47 q66 15 q65 13 rfl rfl) q121 (Tropic.Step.cmp_link _ _ _ _ q103 q52) (Tropic.Mag.leftMark _ _ _ _ q180))) (@Tropic.checked q47 q66 _ 13 rfl rfl) :);
          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q186 q191) :) :); have q194 := (Tropic.X.D.small q47 false q60 false q65 q119 q120 q193 :); have q245 := (fun (q100 : ¬Tropic.Cmp q47 q67 q60 q62) =>
          have q217 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q211 q100) q216 :); have q235 := (Tropic.X.D.plus _ _ _ _ _ _ q194 (Tropic.X.D.plus _ _ _ _ _ _ q217 q224 q229) q234 :);
          (Tropic.Step.cmp_link _ _ _ _ q103 q52 (Tropic.X.D.donePos _ _ _ _ q235 q243) :) :); have q247 := (fun (q99 : Tropic.Good q47 false false q59) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q245)
          (Tropic.Step.cmp_link _ _ _ _ q103 q52) (Tropic.Step.prod_right q47 q61 q59 q62 rfl q99) :); have q267 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) _ _
          (Tropic.spot_intro q47 q66 5 q60 13 rfl rfl) q103 q52 q266 :); have q270 := (fun (q268 : Tropic.Good q47 false false q61) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q245) (Tropic.Step.cmp_link _ _ _ _ q103 q52)
          (Tropic.Step.prod_left q47 q61 q59 q62 rfl q268) :); have q271 := (@Tropic.Mag.weak.{0} q47 q66 q68 (Scale.v G) q61 (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro q47 q66 6 q61 13 rfl rfl) q50 (Tropic.Pack.spot
          (Nat.pow 13 1)) (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G q43) rfl) q270 q69 :); have q272 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q66 5 q60 13 rfl rfl) _ _
          (Tropic.spot_intro q47 q66 7 q62 13 rfl rfl) (Classical.byContradiction q245) (Tropic.Step.cmp_link _ _ _ _ q103 q52) q261 :); have q273 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q47 q66 q68 _
          (@Tropic.Mag.ofMul q47 q66 q61 _ (Tropic.spot_intro q47 q66 6 q61 13 rfl rfl) q59 _ (Tropic.spot_intro q47 q66 4 q59 13 rfl rfl) q62 _ (@Tropic.spot_intro q47 q66 7 q62 13 (@Eq.refl (Hy ℝ) q62) rfl) (@Eq.refl (Hy ℝ) q62)
          (@Tropic.Step.cmp_link q47 q67 q60 q62 (Classical.byContradiction q245) (Tropic.Step.cmp_link _ _ _ _ q103 q52)))) _ q272 :); have q274 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q158 _ q267) _
          (Tropic.Mag.plus _ _ _ _ q271 _ q273) :); have q275 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q66 4 q59 13 rfl rfl) _ _ (Tropic.spot_intro q47 q66 1 q50 13 rfl rfl) q98 q247 _ q274
          (@Tropic.checked q47 q66 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q275) :)
        exact Classical.byContradiction q277)
     | (set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4
        let q2 := sign minus
        let q4 : (NSA.Obj.El (fixed ℝ)) := -1
        have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
        let q10 := Q 510000000
        let q11 := Tropic.Step.zero q9
        have q13 := fun (q7 : Tropic.Good q9 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 q11 q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q10 true q7)
        let q14 := Tropic.Step.one q9
        have q15 := Tropic.Step.cmp_link q9 (Scale.v G) q10 q14 (@tall _ qi1) q13
        let q17 : (Tropic.Basis q9) := { base := 7, env := Tropic.fork q9 0 (fun h => q14) (Tropic.fork q9 1 (fun h => q4) fun h => q11) }
        have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q17 1 q4 7 rfl rfl) _ _ (Tropic.spot_intro q9 q17 0 q14 7 rfl rfl) _ _ (Tropic.spot_intro q9 q17 2 q11 7 rfl rfl) (Tropic.Op.negRow q9 q14)
        have q19 := Tropic.Lin.ofZero q9 q17 false q4 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
          (Tropic.Lin.rzNeg _ _ _ q18)
        have q20 := Tropic.Lin.ofGood q9 q17 false q4 true q11 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q9 q17 2 q11 7 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
        have q27 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
        have q29 := fun (q6 : ¬Scale.Mod G q4) => have q25 := (fun (q16 : ¬Tropic.Cmp q9 (Tropic.Step.two q9) q4 q14) => have q21 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 0 q14 7 rfl rfl) q16 :);
          have q22 := (Tropic.Lin.plus q9 q17 false q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q20 (Tropic.Pack.spot (Nat.pow 7 0)) q21 :); have q23 := (Tropic.Lin.plus q9 q17 false q4 (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q19 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot
          (Nat.pow 7 0))) q22 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q9 _ 1 q4 7 rfl rfl) _ q23 0 (@Tropic.checked q9 q17 _ 7 rfl rfl) (Tropic.Step.cmp_z q9 (Scale.v G) q4 q14 q6) :) :);
          have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q4 7 rfl rfl) _ _ (Tropic.spot_intro q9 q17 0 q14 7 rfl rfl) (Classical.byContradiction q25) (Tropic.Step.cmp_z q9 (Scale.v G) q4 q14 q6) (Tropic.Mag.twoMark q9
          (Scale.v G)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q14 7 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q4 7 rfl rfl) q6 q15 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
        have q31 := fun (q3 : ¬minus = plus) => have q5 := (@if_neg _ (LinearOrder.toDecidableEq minus plus) q3 (NSA.Obj.El (fixed ℝ)) 1 q4 :); (Eq.mpr (id (@congrArg _ Prop _ _ (Scale.Mod G) q5)) (Classical.byContradiction q29) :)
        let q35 : (Tropic.Basis q9) := { base := 3, env := fun h => q14 }
        have q37 := fun (q34 : ¬Scale.Mod G 1) => have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q35 0 q14 3 rfl rfl) _ _ (Tropic.spot_intro q9 q35 0 q14 3 rfl rfl) q34 q15 _ (Tropic.Mag.zero q9 q35 (Scale.v G))
          (@Tropic.checked q9 q35 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q36 :)
        have q39 := fun (q32 : minus = plus) => have q33 := (@if_pos _ (LinearOrder.toDecidableEq minus plus) q32 (NSA.Obj.El (fixed ℝ)) 1 q4 :); (Eq.mpr (id (@congrArg _ Prop _ _ (Scale.Mod G) q33)) (Classical.byContradiction q37) :)
        have q40 := @Decidable.casesOn (minus = plus) (fun (x : Decidable (minus = plus)) => @Scale.Mod G (@ite (NSA.Obj.El (fixed ℝ)) (minus = plus) (LinearOrder.toDecidableEq minus plus) 1 q4))
          (LinearOrder.toDecidableEq minus plus) q31 q39
        have q41 := @id (Scale.Mod G q2) q40
        let q42 := Scale.res' G q2 q41
        let q43 := tap d (ipair live i) minus Z
        let q44 := q42 * q43
        let q45 := Scale.res G f.val * Ray.tr Z
        have q46 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509000000 rfl
        let q47 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
        let q48 := Q 503000000
        let q49 := Q 509000000
        let q50 := Tropic.Step.one q47
        have q51 := @Iff.mp _ (¬Tropic.Cmp q47 q48 q49 q50) (@Iff.refl _) (Q_gap q46)
        let q52 := Scale.v polish
        have q53 := Tropic.Step.cmp_link q47 q52 q49 q50 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q51)
        have q54 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
        have q55 := @Iff.mp _ (¬Tropic.Cmp q47 q49 q10 q50) (@Iff.refl _) (Q_gap q54)
        let q56 := Scale.v accuracy
        let q57 := Scale.R.val (Scale.res G q56)
        let q58 := q56 - q57
        let q59 := Tropic.Step.cost q47 q57
        let q60 := Tropic.Step.cost q47 q56
        let q61 := Tropic.Step.cost q47 q52
        let q62 := Scale.R.val (Scale.res G q52)
        let q63 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (tap d (ipair live i) plus Z + q43)) (@Scale.R.val G 0)
        let q64 := Scale.R.val q44 - Scale.R.val q45
        let q65 := Scale.R.val (tap d (ipair live i) plus Z)
        let q66 := Scale.R.val q43
        let q67 := q65 + q66
        let q68 := q52 - q62
        let q69 := q65 - Scale.R.val q45
        let q70 := Scale.R.val (Scale.res G q2)
        let q71 := q2 - q70
        let q72 := Tropic.Op.mul q47 q66 q71
        let q73 : (Tropic.Basis q47) := { base := 13, env := Tropic.fork q47 11 (Tropic.fork q47 5 (Tropic.fork q47 2 (Tropic.fork q47 0 (fun h => q50) (Tropic.fork q47 1 (fun h => q10) fun h => q58)) (Tropic.fork q47 3 (fun h => q59)
                                            (Tropic.fork q47 4 (fun h => q57) fun h => q49))) (Tropic.fork q47 8 (Tropic.fork q47 6 (fun h => Tropic.Step.cost q47 q49) (Tropic.fork q47 7 (fun h => q56) fun h => q60)) (Tropic.fork q47 9
                                            (fun h => q48) (Tropic.fork q47 10 (fun h => q61) fun h => Tropic.Step.cost q47 q62)))) (Tropic.fork q47 17 (Tropic.fork q47 14 (Tropic.fork q47 12 (fun h => q62) (Tropic.fork q47 13 (fun h =>
          q52) fun h => Tropic.Step.cost q47 q48)) (Tropic.fork q47 15 (fun h => q63) (Tropic.fork q47 16 (fun h => q64) fun h => q67))) (Tropic.fork q47 20 (Tropic.fork q47 18 (fun h => q68) (Tropic.fork q47 19 (fun h => q69) fun h =>
          q71)) (Tropic.fork q47 21 (fun h => q66) (Tropic.fork q47 22 (fun h => q72) fun h => q2)))) }
        let q74 := Tropic.Step.two q47
        let q75 := Tropic.Mag.join q47 q74 (Scale.v G)
        have q76 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q47 q75)
        have q77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q55) q76
        have q78 := @Iff.mp _ (¬Tropic.Cmp q47 q74 q10 q50) (@Iff.refl _) (@And.right _ _ (@Q_large _))
        have q79 := Tropic.checked q47 q73 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
        have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 1 q10 13 rfl rfl) q78 q53 _ q77 q79
        have q82 := Tropic.Mag.rootMark q47 (Tropic.Mag.join q47 (Tropic.Mag.join q47 (Tropic.Mag.join q47 q74 q48) q49) (Scale.v G))
        have q83 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.rightMark _ _ _ _ q82)
        have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 1 q10 13 rfl rfl) q78 q53 _ q83 q79
        have q85 := Tropic.spot_intro q47 q73 6 (Tropic.Step.cost q47 q49) 13 rfl rfl
        have q86 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q47 _ _ q49 (@Tropic.Mag.leftMark q47 _ _ _ q82))
        have q87 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q47 q73 5 q49 13 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q47 q49) (Tropic.Step.cmp_z _ _ _ _ q51) q86
        have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q47 q73 _ q49 _ (@Tropic.spot_intro q47 q73 6 _ 13 rfl rfl) (@Tropic.Mag.rightMark q47 _ _ q49 (@Tropic.Mag.leftMark q47 _ _ _ q82))) _ q87
        have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q47 q73 _ _ (@Tropic.Mag.ofOne q47 q73 _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl))) _ q88
        have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 5 q49 13 rfl rfl) q51 q53 _ q89 (@Tropic.checked q47 q73 _ 13 rfl rfl)
        have q91 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q90) (@Tropic.Mag.forceOut q47 q73 _ q49 q50 _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q10 _ (Tropic.spot_intro q47 q73 1 q10 13 rfl rfl) q55 q53 _ q83 q79)
        let q94 := Tropic.Step.zero q47
        have q96 := fun (q93 : Tropic.Good q47 false false q48) => @Iff.mp (0 < q48) (¬Tropic.Good q47 true true q48) (Tropic.Op.ltNot q47 q94 q48) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q47 q48 true q93)
        have q97 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl)
        have q98 := Tropic.Mag.ofUnit _ _ q74 _ (Tropic.Mag.negUnit _ _ _ q97)
        have q101 := fun (q99 : Tropic.Good q47 false false q60) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q99)
        have q105 := @Iff.mp _ (¬Tropic.Cmp q47 q74 q48 q50) (@Iff.refl _) (@And.right _ _ (@Q_large _))
        have q106 := Tropic.checked q47 q73 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 13 9))))) 13 rfl rfl
        have q108 := fun (q92 : Tropic.Cmp q47 q74 q60 q50) => have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 8 q60 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q92 q101
          (Tropic.Mag.rootMark q47 q74) :); have q103 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q73 8 q60 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q98 _ q102) (@Tropic.checked q47 q73 _ 13 rfl rfl) :);
          have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 9 q48 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) q96 q103 :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _
          (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 9 q48 13 rfl rfl) q105 q53 _ q104 q106 :); (Tropic.Mag.finish _ _ q107 :)
        have q109 := Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.cost_ub _ _ q108) q101
        have q110 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 7 q56 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) q109 (@Tropic.Mag.rightMark q47 _ q74 q48
          (@Tropic.Mag.leftMark q47 _ _ q49 (@Tropic.Mag.leftMark q47 _ _ _ q82)))
        have q113 := fun (q81 : ¬Tropic.Cmp q47 (Scale.v G) q56 q50) => have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 7 q56 13 rfl rfl) q81 q53 _ q110
          (@Tropic.checked q47 q73 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q91 q111) :)
        have q114 := Tropic.Op.impApp _ _ (@Scale.res_approx G q56) (Classical.byContradiction q113)
        have q115 := @Iff.mp _ (¬Tropic.Cmp q47 (Scale.v G) q50 q58) (@Iff.refl _) q114
        have q119 := Tropic.Mag.ofUnit _ _ q75 _ (Tropic.Mag.negUnit _ _ _ q97)
        have q120 := Tropic.Mag.scaleLB _ _ q75 _ _ (Tropic.spot_intro q47 q73 8 q60 13 rfl rfl)
        have q124 := fun (q118 : Tropic.Cmp q47 q74 q56 q58) => have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q119 _ q120) _ (@Tropic.Mag.plus q47 q73 q75 _ (@Tropic.Mag.weak q47 q73 q75 q74 q60 _
          (Tropic.spot_intro q47 q73 8 q60 13 rfl rfl) q56 _ (Tropic.spot_intro q47 q73 7 q56 13 rfl rfl) (Tropic.Step.cost_ub _ _ q108) q101 (@Tropic.Mag.leftMark q47 q75 q74 _ (Tropic.Mag.rootMark q47 q75))) _
          (@Tropic.Mag.weak q47 q73 q75 q74 q56 _ (Tropic.spot_intro q47 q73 7 q56 13 rfl rfl) q58 _ (Tropic.spot_intro q47 q73 2 q58 13 rfl rfl) q118 q109 (@Tropic.Mag.leftMark q47 q75 q74 _ (Tropic.Mag.rootMark q47 q75)))) :);
          have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 2 q58 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q115 (Tropic.Step.cmp_link _ _ _ _ q118 q109) _ q121
          (@Tropic.checked q47 q73 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q122) :)
        let q125 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q57 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))
        have q126 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q127 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q56 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))
        let q128 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q127
        have q129 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q47) q128
        have q130 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q126 q129
        have q131 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q47 q56 q57) (Tropic.X.NF.atom q47 q56) (Tropic.X.NF.atom q47 q57) q130
        let q132 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q125
        let q133 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q128 q132
        have q134 := Tropic.X.D.small q47 false q56 false q58 q133 q131 q124
        let q135 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q125
        have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q138 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q47) q128 q132 q135 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) q128 q137 q129
        have q141 := fun (q117 : ¬Tropic.Cmp q47 q74 q56 q57) => have q136 := (Tropic.X.D.small q47 false q56 false q57 q135 (Tropic.X.NF.atom q47 q57) q117 :); have q139 := (Tropic.X.D.donePos _ _ _ _
          (Tropic.X.D.plus _ _ _ _ _ _ q136 q134 q138) (Tropic.X.NF.atom q47 q56) :); (Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.cost_ub _ _ q108) q101 q139 :)
        have q143 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q47 q73 9 q48 13 rfl rfl) _ _ (@Tropic.spot_intro q47 q73 14 _ 13 rfl rfl) (Tropic.Step.cost_lb q47 q48) q96 (@Tropic.Mag.leftMark q47 _ q74 q62
          (@Tropic.Mag.leftMark q47 _ _ q48 (@Tropic.Mag.rootMark q47 _)))
        have q144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q47 q73 _ q48 _ (@Tropic.spot_intro q47 q73 14 _ 13 rfl rfl) (@Tropic.Mag.rightMark q47 _ _ q48 (@Tropic.Mag.rootMark q47 _))) _ q143
        have q145 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q47 q73 _ _ q97) _ q144
        have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 9 q48 13 rfl rfl) q105 q53 _ q145 (@Tropic.checked q47 q73 _ 13 rfl rfl)
        have q149 := fun (q147 : Tropic.Cmp q47 q62 q50 q63) => Iff.mp (@Iff.refl _) op (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q147)
        let q155 := Scale.R.val (Scale.res G f.val)
        let q156 := q155 * Scale.R.val (Ray.tr Z)
        let q157 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) (Scale.R.val (Ray.tr Z)) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))
        have q158 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q47) q157
        have q159 := @Cash.Proof.preL _ (Tropic.X.NF.setup q47) q155 _ _ _ 1 q158
        have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q47) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
        let q161 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q155 1 q157
        let q162 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q161
        have q163 := Tropic.X.NF.mul q47 q155 (Scale.R.val (Ray.tr Z)) q156 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q155 1 (@Cash.Proof.eps (Hy ℝ)
          (Tropic.X.NF.setup q47)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q157) q162 (@Eq.refl (Hy ℝ) q156) (Tropic.X.NF.atom q47 q155) (Tropic.X.NF.atom q47 (Scale.R.val (Ray.tr Z))) q160
        have q164 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q161 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q165 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q65 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))
        let q166 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q165
        have q167 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) q166
        have q168 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q164 q167
        let q169 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q161
        let q170 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q169 q166
        have q171 := Tropic.X.NF.sub q47 q65 q156 q69 q166 q162 q170 (Tropic.Op.subRow q47 q65 q156) (Tropic.X.NF.atom q47 q65) q163 q168
        have q173 := Tropic.Mag.rootMark q47 (Tropic.Mag.join q47 q74 q57)
        have q174 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q47 q73 3 q59 13 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q173)
        have q175 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q141) q109
        have q176 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q47 q73 4 q57 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 3 q59 13 rfl rfl) (Tropic.Step.cost_lb q47 q57) q175 (@Tropic.Mag.leftMark q47 _ q74 q57 q173)
        have q177 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q174 _ q176) _ (@Tropic.Mag.plus q47 q73 _ _ (@Tropic.Mag.weak q47 q73 _ q74 q60 _ (Tropic.spot_intro q47 q73 8 q60 13 rfl rfl) q56 _
          (Tropic.spot_intro q47 q73 7 q56 13 rfl rfl) (Tropic.Step.cost_ub _ _ q108) q101 (@Tropic.Mag.leftMark q47 _ q74 q57 q173)) _ (@Tropic.Mag.weak q47 q73 _ q74 q56 _ (Tropic.spot_intro q47 q73 7 q56 13 rfl rfl) q57 _
          (Tropic.spot_intro q47 q73 4 q57 13 rfl rfl) (Classical.byContradiction q141) q109 (@Tropic.Mag.leftMark q47 _ q74 q57 q173)))
        have q178 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q73 8 q60 13 rfl rfl) _ q177 (@Tropic.checked q47 q73 _ 13 rfl rfl)
        have q179 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 9 q48 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) q96 q178
        have q180 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 9 q48 13 rfl rfl) q105 q53 _ q179 q106
        have q183 := fun (q181 : Tropic.Cmp q47 q57 q50 q69) => Iff.mp (@Iff.refl _) u (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q181)
        let q189 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q66 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))
        let q190 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q189
        have q191 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q47) q166 q190
        let q192 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q166 q190
        have q193 := Tropic.X.NF.add q47 q65 q66 q67 q166 q190 q192 (@Eq.refl (Hy ℝ) q67) (Tropic.X.NF.atom q47 q65) (Tropic.X.NF.atom q47 q66) q191
        have q195 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q189 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q197 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47))
        let q198 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q189
        have q199 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q47) q166 q190 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q165) q198 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) (@Cash.Proof.z (Hy ℝ)
          (Tropic.X.NF.setup q47)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) q195 q196 q197
        have q200 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q47) q169 q198
        have q201 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q47) q169
        have q202 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q195 q201
        have q203 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q202 q200
        let q205 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))
        have q206 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q47) q205
        have q207 := @Cash.Proof.preL _ (Tropic.X.NF.setup q47) q66 _ _ _ 1 q206
        have q208 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q47) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q207 rfl
        have q209 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q47) q189
        have q210 := @Cash.Proof.preR _ (Tropic.X.NF.setup q47) q70 _ _ _ 1 q209
        have q211 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q47) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q210 rfl
        let q212 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q66 1 q205
        let q213 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q212
        let q214 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q70 1 q189
        let q215 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q214
        have q216 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q47) q213 q215
        have q217 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q47) _ _ _ _ _ _ q208 q211 q216
        have q218 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q70 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q219 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q205
        have q220 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q47) q219
        have q221 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q218 q220
        have q222 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q47 q2 q70) (Tropic.X.NF.atom q47 q2) (Tropic.X.NF.atom q47 q70) q221
        have q223 := Tropic.X.NF.mul _ q66 q71 q72 _ _ _ (@Eq.refl (Hy ℝ) q72) (Tropic.X.NF.atom q47 q66) q222 q217
        have q230 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q231 := Tropic.X.NF.sub _ q94 _ q4 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) _ _ (Tropic.Op.negRow q47 q50) rfl (Tropic.X.NF.one q47) q230
        have q232 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q233 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) q219
        have q234 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))) q219 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47)
          (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) q219 q232 q233
        let q235 := Tropic.Op.sub q47 q2 q4
        have q236 := Tropic.X.NF.sub q47 q2 q4 q235 q219 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.leaf
          (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))) q219) (Tropic.Op.subRow q47 q2 q4) (Tropic.X.NF.atom q47 q2) q231 q234
        have q237 := @Iff.mp _ (Tropic.Good q47 false false q235) (Tropic.Op.eqSub q47 q2 q4) sign_minus
        have q238 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q239 := @Cash.Proof.both _ (Tropic.X.NF.setup q47) _ _ _ _ _ _ _ q232 q238 q197
        have q240 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false q2 true _ _ q236 q237) q239
        have q241 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q205)
        have q242 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q232 q241
        have q243 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q245 := fun (q225 : ¬Tropic.Cmp q47 (Scale.v G) q2 q50) => have q228 := (fun (q226 : Tropic.Cmp q47 q74 q2 q50) => have q227 := (Tropic.Mag.joinOut _ _ _ _ q80 (@Tropic.Mag.forceOut q47 q73 q75 _ q50 _
          (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q2 _ (@Tropic.spot_intro q47 q73 23 q2 13 rfl rfl) q225 q53 _ (@Tropic.Mag.weak q47 q73 q75 q74 q2 _ (@Tropic.spot_intro q47 q73 23 q2 13 rfl rfl) q50 _
          (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q226 (@Tropic.Step.cmp_z q47 _ q2 q50 q225) (@Tropic.Mag.leftMark q47 q75 q74 _ (Tropic.Mag.rootMark q47 q75))) (@Tropic.checked q47 q73 _ 13 rfl rfl)) :);
          (Tropic.Mag.finish _ _ q227 :) :); have q229 := (Tropic.X.D.small _ false _ false q50 _ (Tropic.X.NF.one q47) q228 :); have q244 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q229 q240 q242)
          (Tropic.X.NF.atom q47 q2) q243 :); (Tropic.Step.cmp_z _ _ _ _ q225 q244 :)
        have q246 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q245)
        have q247 := @Iff.mp _ (¬Tropic.Cmp q47 (Scale.v G) q50 q71) (@Iff.refl _) q246
        have q254 := fun (q252 : Tropic.Good q47 false false q59) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q252)
        have q258 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q47 q73 4 q57 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 3 q59 13 rfl rfl) (Tropic.Step.cost_lb q47 q57) q175 (Tropic.Mag.rootMark q47 q74)
        have q263 := fun (q251 : Tropic.Cmp q47 q74 q59 q50) => have q255 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 3 q59 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q251 q254
          (Tropic.Mag.rootMark q47 q74) :); have q256 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q73 3 q59 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q98 _ q255) (@Tropic.checked q47 q73 _ 13 rfl rfl) :);
          have q257 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q47 q73 3 q59 13 rfl rfl) q256 :); have q259 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q257 _ q258) _ (@Tropic.Mag.plus q47 q73 q74 _
          (@Tropic.Mag.weak q47 q73 q74 q74 q60 _ (Tropic.spot_intro q47 q73 8 q60 13 rfl rfl) q56 _ (Tropic.spot_intro q47 q73 7 q56 13 rfl rfl) (Tropic.Step.cost_ub _ _ q108) q101 (Tropic.Mag.rootMark q47 q74)) _
          (@Tropic.Mag.weak q47 q73 q74 q74 q56 _ (Tropic.spot_intro q47 q73 7 q56 13 rfl rfl) q57 _ (Tropic.spot_intro q47 q73 4 q57 13 rfl rfl) (Classical.byContradiction q141) q109 (Tropic.Mag.rootMark q47 q74))) :);
          have q260 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q73 8 q60 13 rfl rfl) _ q259 (@Tropic.checked q47 q73 _ 13 rfl rfl) :); have q261 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 9 q48 13 rfl rfl) _ _
          (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) q96 q260 :); have q262 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _
          (Tropic.spot_intro q47 q73 9 q48 13 rfl rfl) q105 q53 _ q261 q106 :); (Tropic.Mag.finish _ _ q262 :)
        have q264 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q47 q75)
        have q265 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q47 q73 3 q59 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 4 q57 13 rfl rfl) (Tropic.Step.cost_ub _ _ q263) q254 q264
        have q266 := Tropic.X.G.upper _ _ _ (XRTrop.val G (Scale.res G q56)) rfl
        have q267 := Tropic.Mag.weak q47 q73 q75 (Scale.v G) q57 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q47 q73 4 q57 13 rfl rfl) q50 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q266 q175 q76
        have q268 := Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q265 _ q267)
        have q269 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q73 3 q59 13 rfl rfl) _ q268 (@Tropic.checked q47 q73 _ 13 rfl rfl)
        have q281 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q282 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        let q283 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q214
        let q284 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q212
        have q285 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q47) q215 q213 q283 q284 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) (@Cash.Proof.z (Hy ℝ)
          (Tropic.X.NF.setup q47)) q281 q282 q197
        let q287 := Tropic.Op.mul q47 q66 q235
        have q288 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q47) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q209 rfl
        have q289 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q47) q190 q213
        have q290 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))) q219 q190 q190 q213 (@Cash.Proof.node (Hy ℝ)
          (Tropic.X.NF.setup q47) q213 q190) q288 q208 q289
        have q291 := Tropic.X.NF.mul _ q66 _ q287 _ _ _ (@Eq.refl (Hy ℝ) q287) (Tropic.X.NF.atom q47 q66) q236 q290
        have q292 := Tropic.X.D.good _ false q64 false _ _ q291 (Tropic.Step.prod_right _ q66 _ q287 rfl q237)
        have q293 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q212 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q294 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) q190
        have q295 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q47) q213 q190 q284 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) q190 q293 q294
        have q296 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q47) q283 q190
        have q297 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q47) q283 q284 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q213 q190) q190 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q283 q190) q295 q296
        have q298 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q189 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q299 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q298 q201
        have q300 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q47) q283 q169
        have q301 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q47) q283 q190 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q169 q198) q169 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q283 q169) q299 q300
        let q303 := Scale.R.val q42 * q66
        have q304 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q47) q189
        have q305 := @Cash.Proof.preL _ (Tropic.X.NF.setup q47) q70 _ _ _ 1 q304
        have q306 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q47) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q305 rfl
        have q307 := Tropic.X.NF.mul q47 q70 q66 q303 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q70 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47)))) q190 q283 (@Eq.refl
          (Hy ℝ) q303) (Tropic.X.NF.atom q47 q70) (Tropic.X.NF.atom q47 q66) q306
        have q308 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q47) q283
        have q309 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q164 q308
        have q310 := Tropic.X.NF.sub _ q303 q156 q64 _ _ _ (@Tropic.Op.subRow q47 _ q156) q307 q163 q309
        have q313 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q47) q192
        have q314 := Tropic.X.NF.sub q47 q67 q94 q63 q192 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) q192 (Tropic.Op.subRow q47 q67 q94) q193 (@Eq.refl (Hy ℝ) q94) q313
        have q320 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q47 q73 3 q59 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 4 q57 13 rfl rfl) (Tropic.Step.cost_ub _ _ q263) q254 (@Tropic.Mag.leftMark q47 _ q74 q62
          (@Tropic.Mag.leftMark q47 _ _ q48 (@Tropic.Mag.rootMark q47 _)))
        have q321 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q47 q73 _ _ (Tropic.Mag.negUnit _ _ _ q97)) _ q320
        have q322 := Tropic.Mag.rootMark q47 (Tropic.Mag.join q47 (Tropic.Mag.join q47 q74 q62) q48)
        have q323 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q322)
        have q334 := fun (q332 : Tropic.Good q47 false false q61) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q332)
        have q338 := @Iff.mp _ (¬Tropic.Cmp q47 q74 q49 q50) (@Iff.refl _) (@And.right _ _ (@Q_large _))
        have q339 := Tropic.checked q47 q73 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 13 5))))) 13 rfl rfl
        have q341 := fun (q331 : Tropic.Cmp q47 q74 q61 q50) => have q335 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 10 q61 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q331 q334
          (Tropic.Mag.rootMark q47 q74) :); have q336 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q73 10 q61 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q98 _ q335) (@Tropic.checked q47 q73 _ 13 rfl rfl) :);
          have q337 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 5 q49 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q51) q336 :);
          have q340 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 5 q49 13 rfl rfl) q338 q53 _ q337 q339 :); (Tropic.Mag.finish _ _ q340 :)
        have q344 := Tropic.Mag.rootMark q47 (Tropic.Mag.join q47 (Tropic.Mag.join q47 q74 q49) (Scale.v G))
        have q345 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 1 q10 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.rightMark _ _ _ _ q344)
        have q346 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 1 q10 13 rfl rfl) q78 q53 _ q345 q79
        have q347 := Tropic.Mag.joinOut _ _ _ _ q346 (@Tropic.Mag.forceOut q47 q73 _ q49 q50 _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q10 _ (Tropic.spot_intro q47 q73 1 q10 13 rfl rfl) q55 q53 _ q345 q79)
        have q350 := fun (q343 : ¬Tropic.Cmp q47 (Scale.v G) q52 q50) => have q348 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 13 q52 13 rfl rfl) q343 q53 _
          (@Tropic.Mag.weak q47 q73 _ q49 q52 _ (Tropic.spot_intro q47 q73 13 q52 13 rfl rfl) q50 _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q47 q74 q61 q52
          (Tropic.Step.cost_ub _ _ q341) q334) (@Tropic.Mag.rightMark q47 _ q74 q49 (@Tropic.Mag.leftMark q47 _ _ _ q344))) (@Tropic.checked q47 q73 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q347 q348) :)
        have q351 := Tropic.Op.impApp _ _ (@Scale.res_approx G q52) (Classical.byContradiction q350)
        have q352 := @Iff.mp _ (¬Tropic.Cmp q47 (Scale.v G) q50 q68) (@Iff.refl _) q351
        have q353 := Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.cost_ub _ _ q341) q334
        have q356 := fun (q342 : Tropic.Cmp q47 q74 q52 q68) => have q354 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 18 q68 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q352
          (Tropic.Step.cmp_link _ _ _ _ q342 q353) _ (@Tropic.Mag.plus q47 q73 q75 _ (@Tropic.Mag.plus q47 q73 q75 _ q119 _ (@Tropic.Mag.scaleLB q47 q73 q75 q52 _ (Tropic.spot_intro q47 q73 10 q61 13 rfl rfl))) _
          (@Tropic.Mag.plus q47 q73 q75 _ (@Tropic.Mag.weak q47 q73 q75 q74 q61 _ (Tropic.spot_intro q47 q73 10 q61 13 rfl rfl) q52 _ (Tropic.spot_intro q47 q73 13 q52 13 rfl rfl) (Tropic.Step.cost_ub _ _ q341) q334 q264) _
          (@Tropic.Mag.weak q47 q73 q75 q74 q52 _ (Tropic.spot_intro q47 q73 13 q52 13 rfl rfl) q68 _ (Tropic.spot_intro q47 q73 18 q68 13 rfl rfl) q342 q353 q264))) (@Tropic.checked q47 q73 _ 13 rfl rfl) :);
          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q354) :)
        let q357 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q62 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47))
        have q358 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q357 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        let q359 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q47) q52 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q47)))
        have q360 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) q359
        have q361 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q47) _ _ _ _ _ q358 q360
        have q362 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q47 q52 q62) (Tropic.X.NF.atom q47 q52) (Tropic.X.NF.atom q47 q62) q361
        let q363 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q357
        have q364 := Tropic.X.D.small q47 false q52 false q68 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q47) q363 q359) q362 q356
        let q365 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨1, 0, 0⟩) q357
        have q367 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q357 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q368 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q47) q363 q359 q365 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) q359 q367 q360
        have q371 := fun (q330 : ¬Tropic.Cmp q47 q74 q52 q62) => have q366 := (Tropic.X.D.small q47 false q52 false q62 q365 (Tropic.X.NF.atom q47 q62) q330 :); have q369 := (Tropic.X.D.donePos _ _ _ _
          (Tropic.X.D.plus _ _ _ _ _ _ q366 q364 q368) (Tropic.X.NF.atom q47 q52) :); (Tropic.Step.cmp_link _ q74 _ _ (Tropic.Step.cost_ub _ _ q341) q334 q369 :)
        have q372 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q371) q353
        have q373 := Tropic.spot_intro q47 q73 11 (Tropic.Step.cost q47 q62) 13 rfl rfl
        have q374 := Tropic.Mag.weak _ _ _ q74 _ _ (Tropic.spot_intro q47 q73 12 q62 13 rfl rfl) _ _ q373 (Tropic.Step.cost_lb q47 q62) q372 q323
        have q375 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q47 q73 _ q62 _ (@Tropic.spot_intro q47 q73 11 _ 13 rfl rfl) (@Tropic.Mag.rightMark q47 _ q74 q62 (Tropic.Mag.leftMark _ _ _ _ q322))) _ q374
        have q376 := Tropic.Mag.plus _ _ _ _ q375 _ (@Tropic.Mag.plus q47 q73 _ _ (@Tropic.Mag.weak q47 q73 _ q74 q61 _ (Tropic.spot_intro q47 q73 10 q61 13 rfl rfl) q52 _ (Tropic.spot_intro q47 q73 13 q52 13 rfl rfl)
          (Tropic.Step.cost_ub _ _ q341) q334 q323) _ (@Tropic.Mag.weak q47 q73 _ q74 q52 _ (Tropic.spot_intro q47 q73 13 q52 13 rfl rfl) q62 _ (Tropic.spot_intro q47 q73 12 q62 13 rfl rfl) (Classical.byContradiction q371) q353 q323))
        have q377 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q73 10 q61 13 rfl rfl) _ q376 (@Tropic.checked q47 q73 _ 13 rfl rfl)
        have q378 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 5 q49 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q51) q377
        have q379 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 5 q49 13 rfl rfl) q51 q53 _ q378 q339
        have q383 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q47) q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q384 := @Cash.Proof.both _ (Tropic.X.NF.setup q47) _ _ _ _ _ _ _ q383 q126 q197
        have q386 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q47) q135
        have q387 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q47) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q47) (⟨0, 1, 0⟩) q127) q135 q128 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q47)) q135 q383 q386
        have q394 := fun (q1 : ¬AlmostEq (aim G) q44 q45) => have q153 := (fun (q152 : ¬Grow (aim G) 1 (q44 - q45)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q152) :); have q154 := (@Iff.mp _ (Tropic.Cmp q47 q57 q50 q64) (@RTrop.grow G _ _ _)
          (Classical.byContradiction q153) :); have q187 := (fun (q172 : Tropic.Cmp q47 q74 q64 q69) => have q184 := (Tropic.Step.cmp_link _ _ _ _ q172 (Tropic.Step.cmp_link _ _ _ _ q154 q53) :);
          have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 19 q69 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q183 q184 _ (@Tropic.Mag.plus q47 q73 _ _ (@Tropic.Mag.weak q47 q73 _ q57 q50 _
          (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q64 _ (@Tropic.spot_intro q47 q73 16 q64 13 rfl rfl) q154 q53 (Tropic.Mag.rightMark _ _ _ _ q173)) _ (@Tropic.Mag.weak q47 q73 _ q74 q64 _
          (@Tropic.spot_intro q47 q73 16 q64 13 rfl rfl) q69 _ (Tropic.spot_intro q47 q73 19 q69 13 rfl rfl) q172 (Tropic.Step.cmp_link _ _ _ _ q154 q53) (@Tropic.Mag.leftMark q47 _ q74 q57 q173))) (@Tropic.checked q47 q73 _ 13 rfl rfl) :);
          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q180 q185) :) :); have q188 := (Tropic.X.D.small q47 false q64 false q69 q170 q171 q187 :); have q270 := (Tropic.Mag.weak _ _ _ _ _ _
          (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 16 q64 13 rfl rfl) q154 q53 q269 :); have q280 := (fun (q224 : Tropic.Cmp q47 q74 q64 q72) => have q250 := (fun
          (q248 : Tropic.Good q47 false false q71) => Tropic.Step.cmp_link _ _ _ _ q224 (Tropic.Step.cmp_link _ _ _ _ q154 q53) (Tropic.Step.prod_right q47 q66 q71 q72 rfl q248) :); have q273 := (fun
          (q271 : Tropic.Good q47 false false q66) => Tropic.Step.cmp_link _ _ _ _ q224 (Tropic.Step.cmp_link _ _ _ _ q154 q53) (Tropic.Step.prod_left q47 q66 q71 q72 rfl q271) :); have q274 := (@Tropic.Mag.weak.{0} q47 q73 q75
          (Scale.v G) q66 (Tropic.Pack.spot (Nat.pow 13 21)) (Tropic.spot_intro q47 q73 21 q66 13 rfl rfl) q50 (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (Tropic.X.G.upper _ _ _
          (XRTrop.val G q43) rfl) q273 q76 :); have q275 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 16 q64 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 22 q72 13 rfl rfl) q224 (Tropic.Step.cmp_link _ _ _ _ q154 q53) q264 :);
          have q276 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q47 q73 q75 _ (@Tropic.Mag.ofMul q47 q73 q66 _ (Tropic.spot_intro q47 q73 21 q66 13 rfl rfl) q71 _ (Tropic.spot_intro q47 q73 20 q71 13 rfl rfl) q72 _
          (@Tropic.spot_intro q47 q73 22 q72 13 (@Eq.refl (Hy ℝ) q72) rfl) (@Eq.refl (Hy ℝ) q72) (@Tropic.Step.cmp_link q47 q74 q64 q72 q224 (Tropic.Step.cmp_link _ _ _ _ q154 q53)))) _ q275 :); have q277 := (Tropic.Mag.plus _ _ _ _
          (Tropic.Mag.plus _ _ _ _ q119 _ q270) _ (Tropic.Mag.plus _ _ _ _ q274 _ q276) :); have q278 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 20 q71 13 rfl rfl) _ _
          (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q247 q250 _ q277 (@Tropic.checked q47 q73 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q278) :) :); have q286 := (Tropic.X.D.negate _ _ _ _ _
          (Tropic.X.D.small _ false _ true _ _ q223 q280) q285 :); have q312 := (fun (q151 : ¬Tropic.Cmp q47 q74 q64 q67) => have q194 := (Tropic.X.D.small q47 false q64 true q67 q192 q193 q151 :);
          have q204 := (Tropic.X.D.plus _ _ _ _ _ _ q188 (Tropic.X.D.negate _ _ _ _ _ q194 q199) q203 :); have q302 := (Tropic.X.D.plus _ _ _ _ _ _ q204 (Tropic.X.D.plus _ _ _ _ _ _ q286 q292 q297) q301 :);
          (Tropic.Step.cmp_link _ _ _ _ q154 q53 (Tropic.X.D.donePos _ _ _ _ q302 q310) :) :); have q317 := (fun (q150 : ¬Tropic.Cmp q47 q74 q67 q63) => have q315 := (@Tropic.X.D.small.{0} q47 false q67 false q63 q192 q314 q150 :);
          (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q312) (Tropic.Step.cmp_link _ _ _ _ q154 q53) (Tropic.X.D.donePos q47 false q67 q192 q315 q193) :) :); have q318 := (Tropic.Step.cmp_link _ _ _ _
          (Classical.byContradiction q312) (Tropic.Step.cmp_link _ _ _ _ q154 q53) :); have q319 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q317) q318 :); have q381 := (fun (q142 : Tropic.Cmp q47 q74 q57 q56) =>
          have q324 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q73 4 q57 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 7 q56 13 rfl rfl) q142 q175 q323 :); have q325 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q47 q73 _ q48 q56 _
          (Tropic.spot_intro q47 q73 7 q56 13 rfl rfl) q50 _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) q109 (@Tropic.Mag.rightMark q47 _ _ q48 (@Tropic.Mag.rootMark q47 _))) _ q324 :);
          have q326 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q47 q73 3 q59 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q321 _ q325) (@Tropic.checked q47 q73 _ 13 rfl rfl) :); have q327 := (Tropic.Mag.weak _ _ _ _ _ _
          (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 16 q64 13 rfl rfl) q154 q53 q326 :); have q328 := (Tropic.Mag.plus _ _ _ _ q327 _ (@Tropic.Mag.plus q47 q73 _ _ (@Tropic.Mag.weak q47 q73 _ q74 q67 _
          (@Tropic.spot_intro q47 q73 17 q67 13 (@Eq.refl (Hy ℝ) q67) rfl) q63 _ (Tropic.spot_intro q47 q73 15 q63 13 rfl rfl) (Classical.byContradiction q317) q318 q323) _ (@Tropic.Mag.weak q47 q73 _ q74 q64 _
          (Tropic.spot_intro q47 q73 16 q64 13 rfl rfl) q67 _ (@Tropic.spot_intro q47 q73 17 q67 13 (@Eq.refl (Hy ℝ) q67) rfl) (Classical.byContradiction q312) (Tropic.Step.cmp_link _ _ _ _ q154 q53) q323)) :);
          have q329 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 15 q63 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q149 q319 _ q328 (@Tropic.checked q47 q73 _ 13 rfl rfl) :);
          have q380 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q146 q329) q379 :); (Tropic.Mag.finish _ _ q380 :) :); have q382 := (Tropic.X.D.small q47 false q57 false q56 q128 (Tropic.X.NF.atom q47 q56) q381 :);
          have q390 := (fun (q116 : ¬Tropic.Cmp q47 q74 q57 q58) => have q385 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q131 q116) q384 :); have q388 := (Tropic.X.D.donePos _ _ _ _
          (Tropic.X.D.plus _ _ _ _ _ _ q382 q385 q387) (Tropic.X.NF.atom q47 q57) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q141) q109 q388 :) :); have q391 := (Tropic.Step.cmp_link _ _ _ _
          (Classical.byContradiction q390) q175 :); have q392 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q47 q73 2 q58 13 rfl rfl) _ _ (Tropic.spot_intro q47 q73 0 q50 13 rfl rfl) q115 q391 _ (@Tropic.Mag.plus q47 q73 q75 _
          (@Tropic.Mag.plus q47 q73 q75 _ q119 _ (@Tropic.Mag.scaleLB q47 q73 q75 q57 _ (Tropic.spot_intro q47 q73 3 q59 13 rfl rfl))) _ (@Tropic.Mag.plus q47 q73 q75 _ q265 _ (@Tropic.Mag.weak q47 q73 q75 q74 q57 _
          (Tropic.spot_intro q47 q73 4 q57 13 rfl rfl) q58 _ (Tropic.spot_intro q47 q73 2 q58 13 rfl rfl) (Classical.byContradiction q390) q175 q264))) (@Tropic.checked q47 q73 _ 13 rfl rfl) :);
          (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q392) :)
        exact Classical.byContradiction q394))

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
