-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Tune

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

abbrev Full (p : Concert) (V : C.Obj) := Cert V accuracy certRadius lanes p.menu

def exactSheet (c : Full p V) : Sheet p V :=
  fun v l => c.flag (play v) l

/-- Restrict output to key grid and round flags to score grid. -/
def printed (c : Full p V) : Sheet p V :=
  fun v l => (exactSheet c v l).round (grid G).ends

omit [Big G] in
theorem legal_exactSheet (c : Full p V) : Legal (exactSheet c) := by unfold exactSheet; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (c.legal J_1) (plot_opack (legal_auto p.I J_1) (legal_auto
                                                                       (fixed ℝ) J_1) (plot_fun fun J_2 r_1 x_2 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push
                                                                       ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (-limit)) J_2) (Transfer.Prog.plot_read
                                                                       ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                                                       (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
                                                                       (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
                                                                       (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty
                                                                       (count + 1)) J_2) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J_2) (legal_auto p.I J_2)) (legal_auto Key J_2)) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                                       (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)))))) (legal_auto step J_2))))))) ‹Plot x_1›
theorem legal_printed (c : Full p V) : Legal (printed c) := by unfold printed; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_round J_1) (legal_auto V J_1)) (legal_auto
                                                                 (grid G) J_1)) (Plot.app (Plot.app (legal_exactSheet c J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (legal_auto
  (Grain.ends (grid G)) J_1)

theorem printed_id (c : Full p V) :
    decode (encode (printed c)) = printed c := by
  refine id_decode (fun _ _ => Flag.round_on ..) ?_ (by exact fun I => legal_printed c I)
  intro v l h
  unfold printed exactSheet
  rw [h,c.zero,(Flag.on_zero grid_zero).round]

omit [Big G] in
theorem relay_id (l : Track p) : relay 1 l = l := by (suffices q0 : ∀ (capture : ℕ) (capture_1 : Type) (l : Fin capture → (capture_1 → Bool) × Bool), DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin capture)) (Equiv.prodCongr (Equiv.refl
                                                        (capture_1 → Bool)) (Equiv.refl Bool))) l = l from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         let q6 := GermKit.U.standard Type
                                                         let q10 := Packet p.I
                                                         let q22 := Lane p.I lanes
                                                         have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 690000000) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ lanes _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _
                                                           (fun ρ => Type) q6 _ (HFin lanes) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q48 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 p.I q4) =>
                                                           have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ p.I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _
                                                           (fun i => Bool) q11 (@Transfer.tr_std q1 Type Bool) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _
                                                           (fun ρ => Type) q6 _ q10 _ (fun i => q4 i → Bool) (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q14
                                                           (@Transfer.tr_std q1 Type Bool) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
                                                           (ProdObj q10 Bit) _ (fun i => (q4 i → Bool) × Bool) q9 q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q47 := (fun (q19 : Reidx q1)
                                                           (q20 : (i : ShelfModel.Sample) → Fin (q2 (q19.run i)) → (q4 (q19.run i) → Bool) × Bool) (q21 : Rep q19.stage l q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
                                                           (HFin lanes) _ (fun i => Fin (q2 (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                           (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx q1 _ _ _ q2 q3 q19))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ p.I _ (fun i => q4 (q19.run i))
                                                           (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q5 q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q24
                                                           (@Transfer.tr_std q19.stage Type Bool) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q6 _ q10 _ (fun i => q4 (q19.run i) → Bool) (@Transfer.Prog.models_empty q19.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i =>
                                                           Bool) q27 (@Transfer.tr_std q19.stage Type Bool) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           Type) q6 _ (ProdObj q10 Bit) _ (fun i => (q4 (q19.run i) → Bool) × Bool) q23 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :);
                                                           have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (q2 (q19.run i)) → (q4 (q19.run i) → Bool) × Bool) (@Transfer.Prog.models_empty q19.stage) q31 :);
                                                           have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i => Fin (q2 (q19.run i)) → (q4 (q19.run i) → Bool) × Bool) q32 q31 :);
                                                           have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 q10) _ q27 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q2
                                                           (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q3 q19) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ p.I _ (fun i => q4 (q19.run i)) q35
                                                           (Rep.reidx q5 q19) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm q10) _ 1 _ (fun i => Equiv.refl (q4 (q19.run i) → Bool)) q36 q34 :);
                                                           have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 p.I lanes 1) _ q37 :); have q39 := (@Transfer.Prog.models_push q19.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                           (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q22 q22) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                           Type) q6 Transfer.Prog.empty q22) q22) (relay 1) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q19.run i)) → (q4 (q19.run i) → Bool) × Bool⟩, Fin (q2 (q19.run i)) → (q4
                                                           (q19.run i) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (q2 (q19.run i)))) (Equiv.prodCongr (Equiv.refl (q4 (q19.run i) → Bool)) (Equiv.refl Bool))) q33 q38 :);
                                                           have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q22 _ l _ q20 q39 q21 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q22 q22
                                                           (relay 1) l) _ q40 :); have q42 := (Transfer.tr_eq _ _ (HEquiv.eval (relay 1) l) _ _ _ q41 q21 :); have q45 := (fun (q43 : ShelfModel.Sample) => q0 (q2 (q19.run q43)) (q4
                                                           (q19.run q43)) (q20 q43) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q42 q45) :) :); (Transfer.discharge _ _ (Track p) _ _ q18 q47 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q50 :)
                                                         exact Transfer.doneClose _ _ q52); clear l; intro capture capture l); rfl

omit [Big G] in
theorem exact_good (c : Full p V) {b g v w}
    (ok : permitted p.menu b g (play v) (play w)) (a) :
    (report (exactSheet c) b a g v w / V.dim).val =ₐ[accuracy.v] ideal b a v w := by
  unfold report hear exactSheet ideal
  rcases ok with ⟨rfl,rfl⟩ | ⟨e,k⟩
  · simp only [↓reduceIte,relay_id]
    exact c.law (play_mod v) (play_mod w) (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := note a
                                               have q3 := @Nat.le_of_ble_eq_true (Nat.succ 502950000) 503000000 rfl
                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                               let q6 := Q 502950000
                                               let q7 := Tropic.Step.one q5
                                               have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 503000000) q7) (@Iff.refl _) (Q_gap q3)
                                               have q9 := Tropic.Step.cmp_link q5 (Scale.v accuracy) (Q 503000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                               let q10 := Tropic.Op.sub q5 |q2| q6
                                               let q11 := Tropic.Op.sub q5 |q2| (Tropic.Op.neg q5 q2)
                                               let q12 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q2) (Tropic.fork q5 2 (fun h => Tropic.Step.cost q5 q6)
                                                                                  (Tropic.fork q5 3 (fun h => q6) fun h => q10))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Q 503000000) (Tropic.fork q5 6 (fun h => Tropic.Op.neg q5 q2)
                                                 fun h => Tropic.Step.zero q5)) (Tropic.fork q5 8 (fun h => q11) (Tropic.fork q5 9 (fun h => |q2|) fun h => Tropic.Op.sub q5 |q2| q2))) }
                                               have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 0 q7 23 rfl rfl)
                                               have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v accuracy) q6) _ q13
                                               have q15 := Tropic.spot_intro q5 q12 2 (Tropic.Step.cost q5 q6) 23 rfl rfl
                                               have q16 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v accuracy) q6)
                                               have q17 := Tropic.Mag.marked _ _ _ _ _ q15 (Tropic.Mag.rightMark _ _ _ _ q16)
                                               have q20 := fun (q18 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                 (Tropic.Step.of_zero q5 q6 true q18)
                                               let q21 := Tropic.Step.two q5
                                               have q22 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v accuracy) q6)
                                               have q23 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q5 q12 3 q6 23 rfl rfl) _ _ q15 (Tropic.Step.cost_lb q5 q6) q20 q22
                                               have q25 := Tropic.spot_intro q5 q12 6 (Tropic.Op.neg q5 q2) 23 rfl rfl
                                               have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q12 8 q11 23 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro q5 q12 9 (|q2|) 23 rfl rfl) (Tropic.Op.subRow q5 (|q2|) (Tropic.Op.neg q5 q2))
                                               have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 q10 _ (Tropic.spot_intro q5 q12 4 q10 23 rfl rfl) q6 _
                                                 (Tropic.spot_intro q5 q12 3 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q12 9 (|q2|) 23 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
                                               have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 6 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) _ _
                                                 (@Tropic.spot_intro q5 q12 7 _ 23 rfl rfl) (@Tropic.Op.negRow q5 q2))) _ q27
                                               have q29 := Tropic.spot_intro q5 q12 7 (Tropic.Step.zero q5) 23 rfl rfl
                                               have q30 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ false q2 true _ _ q29 rfl)
                                               have q33 := Tropic.Lin.radd _ _ _ _ q25 _ _ (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) _ _ q29 (Tropic.Op.negRow q5 q2)
                                               have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 10 _ 23 rfl rfl) q2 _
                                                 (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q12 9 (|q2|) 23 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
                                               have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ q26) _ (@Tropic.Lin.rzTimes q5 q12 _ (@Tropic.Lin.radd q5 q12 q10 _ (Tropic.spot_intro q5 q12 4 q10 23 rfl rfl) q6 _
                                                 (Tropic.spot_intro q5 q12 3 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q12 9 (|q2|) 23 rfl rfl) (@Tropic.Op.subRow q5 _ q6)) 2)
                                               have q36 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q35)
                                               have q37 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                               have q38 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q29 (Tropic.Step.of_zero _ _ false q37)
                                               have q39 := Tropic.Lin.plus _ _ _ _ _ q36 (Tropic.Pack.spot (Nat.pow 23 7)) q38
                                               have q42 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 (|q2|) q6) (note_range a)
                                               have q43 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q12 4 q10 23 rfl rfl) q42
                                               have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q43 2
                                               have q45 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q5 q12 10 _ 23 rfl rfl) (Tropic.Op.maxX q5 q2 (Tropic.Op.neg q5 q2))
                                               have q58 := Tropic.spot_intro q5 q12 5 (Q 503000000) 23 rfl rfl
                                               have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q7 23 rfl rfl) _ _ q58 q8 q9 _ (@Tropic.Mag.weak q5 q12 _ _ _ _ q58 q7 _ (Tropic.spot_intro q5 q12 0 q7 23 rfl rfl)
                                                 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 _ _ q6 q16)) (@Tropic.checked q5 q12 _ 23 rfl rfl)
                                               have q75 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q5 q12 8 q11 23 rfl rfl) (Tropic.Op.maxY q5 q2 (Tropic.Op.neg q5 q2))
                                               have q79 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q5 q12 10 _ 23 rfl rfl) (Tropic.Op.maxX q5 q2 (Tropic.Op.neg q5 q2))
                                               have q81 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q29 (Tropic.Step.of_zero _ _ false q37)
                                               have q82 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q10 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q35)) (Tropic.Pack.spot (Nat.pow 23 7)) q81
                                               have q92 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl
                                               have q95 := fun (q1 : ¬Scale.Mod accuracy q2) => have q61 := (fun (q31 : Tropic.Cmp q5 q21 q2 q11) => have q50 := (fun (q47 : Tropic.Good q5 true true q11) =>
                                                 have q48 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q5 q2 (Tropic.Op.neg q5 q2)) q47 :); (Tropic.Step.cmp_link _ _ _ _ q31 (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q7 q1) q48 :) :);
                                                 have q52 := (fun (q32 : ¬Tropic.Cmp q5 q21 q11 q6) => have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 3 q6 23 rfl rfl) q32 :);
                                                 have q41 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q40 2 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q45 _
                                                 (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) :); (Tropic.Lin.finish q5 q12 true q11 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q5 q12 8 q11 23 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 6)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) 2))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus (Tropic.Pack.times
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q46) 0
                                                 (@Tropic.checked q5 q12 _ 23 rfl rfl) q50 :) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ q31 (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q7 q1) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q5 q12 8 q11 23 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q6 23 rfl rfl) (Classical.byContradiction q52) q53 q22 :); have q55 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.weak q5 q12 _ q21 q2 _ (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) q11 _ (Tropic.spot_intro q5 q12 8 q11 23 rfl rfl) q31 (@Tropic.Step.cmp_z q5 _ q2 q7 q1) q22) _ q54 :);
                                                 have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q14 _ q17) _ (Tropic.Mag.plus _ _ _ _ q23 _ q55) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro q5 q12 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) q1 q9 _ q56 (@Tropic.checked q5 q12 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _
                                                 (Tropic.Mag.joinOut _ _ _ _ q57 q59) :) :); have q62 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q12 8 q11 23 rfl rfl) q61 :); have q66 := (fun
                                                 (q63 : Tropic.Cmp q5 q21 q2 q6) => have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) q1 q9 _
                                                 (@Tropic.Mag.plus q5 q12 _ _ (Tropic.Mag.plus _ _ _ _ q14 _ q17) _ (@Tropic.Mag.plus q5 q12 _ _ q23 _ (@Tropic.Mag.weak q5 q12 _ q21 q2 _ (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) q6 _
                                                 (Tropic.spot_intro q5 q12 3 q6 23 rfl rfl) q63 (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q7 q1) q22))) (@Tropic.checked q5 q12 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _
                                                 (Tropic.Mag.joinOut _ _ _ _ q64 q59) :) :); have q67 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 3 q6 23 rfl rfl) q66 :); have q72 := (fun
                                                 (q24 : ¬Tropic.Cmp q5 q21 q2 q10) => have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q12 4 q10 23 rfl rfl) q24 :); have q69 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.spot (Nat.pow 23 3)) q67 (Tropic.Pack.spot (Nat.pow 23 4)) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q62 _ q69 :);
                                                 (Tropic.Lin.finish q5 q12 false q2 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
                                                 (Nat.pow 23 4))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q70) 0 (@Tropic.checked q5 q12 _ 23 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v accuracy) q2 q7 q1) :) :);
                                                 have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q10 23 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_z q5
                                                 (Scale.v accuracy) q2 q7 q1) q22 :); have q85 := (fun (q83 : Tropic.Good q5 true false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_z q5
                                                 (Scale.v accuracy) q2 q7 q1) (Tropic.Step.sign_zero _ _ q83 q42) :); have q87 := (fun (q74 : ¬Tropic.Cmp q5 q21 q10 q6) => have q76 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                 (Tropic.spot_intro q5 q12 3 q6 23 rfl rfl) q74 :); have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q76 2 :); have q78 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.spot (Nat.pow 23 8)) q75 _ q77 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q79 _ q78 :); (Tropic.Lin.finish q5 q12 true q10 false
                                                 (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q5 q12 4 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.times (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) 2))) (Tropic.Pack.spot (Nat.pow 23 7)))
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q82 _ q80) 1 (@Tropic.checked q5 q12 _ 23 rfl rfl) q85 :) :); have q88 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_z q5
                                                 (Scale.v accuracy) q2 q7 q1) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 4 q10 23 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 q6 23 rfl rfl)
                                                 (Classical.byContradiction q87) q88 q22 :); have q90 := (Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.plus _ _ _ _ q73 _ q89) :); have q91 := (Tropic.Mag.plus _ _ _ _
                                                 (Tropic.Mag.plus _ _ _ _ q14 _ q17) _ q90 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q7 23 rfl rfl) _ _
                                                 (Tropic.spot_intro q5 q12 1 q2 23 rfl rfl) q1 q9 _ q91 q92 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q59) :)
                                               exact Classical.byContradiction q95))
  · simp only [if_neg e]
    apply show ∀ x, accuracy.Tiny x → x =ₐ[accuracy.v] 0 by intro _ _; (set_option backward.isDefEq.respectTransparency false in
                                                                        rename_i qi1 qi2
                                                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                        let q5 := Tropic.Step.one q4
                                                                        have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => qi1) fun h => q5) (Tropic.fork q4 2 (fun h => qi1 - 0) fun h =>
                                                                          Tropic.Step.zero q4) }) 2 (qi1 - 0) 7 rfl rfl
                                                                        have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => qi1) fun h => q5) (Tropic.fork q4 2 (fun h => qi1 - 0) fun h =>
                                                                          Tropic.Step.zero q4) }) 3 (Tropic.Step.zero q4) 7 rfl rfl
                                                                        have q8 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => qi1) fun h => q5) (Tropic.fork q4 2 (fun h => qi1 - 0) fun h =>
                                                                          Tropic.Step.zero q4) }) 0 qi1 7 rfl rfl
                                                                        have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q4 qi1 (Tropic.Step.zero q4))
                                                                        have q10 := Tropic.Lin.ofZero _ _ false (qi1 - 0) _ (Tropic.Lin.rzNeg _ _ _ q9)
                                                                        have q11 := Tropic.Lin.ofGood _ _ false (qi1 - 0) false _ _ q7 rfl
                                                                        let q16 := Q 503000000
                                                                        have q18 := fun (q15 : Tropic.Good q4 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q4 true true q16) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q16)
                                                                          (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q16 true q15)
                                                                        have q19 := Tropic.Step.cmp_link q4 (Scale.v accuracy) q16 q5 (@And.right _ _ (@QS_cmp _)) q18
                                                                        have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => qi1) fun h => q5) (Tropic.fork q4 2 (fun h => qi1 - 0) fun h =>
                                                                          Tropic.Step.zero q4) }) 1 q5 7 rfl rfl
                                                                        have q25 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v accuracy) q5 qi1) (Iff.refl (¬Grow (Scale.v accuracy) 1 qi1)) qi2
                                                                        have q27 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => qi1) fun h => q5) (Tropic.fork q4 2 (fun h => qi1 - 0) fun h =>
                                                                          Tropic.Step.zero q4) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                                                                        have q29 := fun (q1 : ¬AlmostEq (Scale.v accuracy) qi1 0) => have q14 := (fun (q13 : ¬Tropic.Cmp q4 (Scale.v accuracy) q5 (qi1 - 0)) => q1 (@Iff.mpr _ _
                                                                          (@Iff.refl _) q13) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q19 :); have q22 := (fun (q2 : ¬Tropic.Cmp q4 (Tropic.Step.two q4)
                                                                          (qi1 - 0) qi1) => have q12 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                                          (Tropic.Lin.ofSmall _ _ false _ true _ _ q8 q2) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) _
                                                                          (Tropic.Lin.plus _ _ _ _ _ q10 _ q12) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q20 :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _
                                                                          (Classical.byContradiction q22) q20 :); have q26 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ q5 _ q24 _ _ q6 (Classical.byContradiction q14) q19
                                                                          (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ _ _ _ q6 qi1 _ q8 (Classical.byContradiction q22) q20 (@Tropic.Mag.twoMark q4 _)) :);
                                                                          have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q24 q25 q23 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                                        exact Classical.byContradiction q29)
    rcases k with ⟨f,rfl,m⟩ | ⟨m,r,s,t⟩
    · rw [m]
      exact c.cov (play_mod w) f
    · rw [← r]
      rcases t with ⟨a,q⟩ | ⟨a,q⟩ <;> rw [a]
      · exact c.keep_pos s g m q
      · exact c.keep_neg s g m q

/-- Test guarantees survive, through accuracy. -/
theorem printed_good (c : Full p V) (pos : 0 < V.dim) {b g v w}
    (ok : permitted p.menu b g (play v) (play w)) (a) :
    (report (printed c) b a g v w / V.dim).val =ₐ[accuracy.v] ideal b a v w := by
  have h : (report (exactSheet c) b a g v w / V.dim).val =ₐ[accuracy.v]
      (report (printed c) b a g v w / V.dim).val :=
    shake_avg (lx := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (c.legal J) (legal_auto (play v) J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2)
      (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv
      (Lane p.I lanes) (Lane p.I lanes)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane p.I lanes))
      (Lane p.I lanes)) (relay g)) J) ‹Plot x›))) (ly := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (c.legal J) (legal_auto (play w) J)) ‹Plot x›)
      (mx := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_round J) (legal_auto V J)) (legal_auto (grid G) J)) (Plot.app (Plot.app (c.legal J) (legal_auto (play v) J)) (Transfer.Prog.plot_read
                  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
                  (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Lane p.I lanes) (Lane p.I lanes)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane p.I lanes)) (Lane p.I lanes)) (relay g)) J) ‹Plot x›)))) (legal_auto (Grain.ends (grid G)) J))
      (my := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_round J) (legal_auto V J)) (legal_auto (grid G) J)) (Plot.app (Plot.app (c.legal J) (legal_auto (play w) J)) ‹Plot x›)) (legal_auto
      (Grain.ends (grid G)) J)) pos (fun _ => close_round (c.box ..)) (fun _ => close_round (c.box ..))
      (by unfold sound; (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         let q2 := note a
                         let q3 := Scale.res G certRadius
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := Q 508000000
                         let q8 := Tropic.Step.one q6
                         let q10 := Slack 600000000
                         let q11 := Tropic.Step.zero q6
                         have q13 := fun (q9 : Tropic.Good q6 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 q11 q10) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q6 q10 true q9)
                         have q14 := Tropic.Step.cmp_link q6 (Scale.v G) q10 q8 (@tall _ qi1) q13
                         let q15 := Scale.R.val (Scale.res G q2)
                         let q16 := |q15|
                         let q17 := Q 502950000
                         let q18 := q2 - q15
                         let q19 := Tropic.Op.neg q6 q15
                         let q20 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 11 (Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => certRadius - Scale.R.val q3) (Tropic.fork q6 1 (fun h => q8) fun h => q7))
                                                            (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q6 (Q 509999999)))) (Tropic.fork q6 8 (Tropic.fork q6 6
                                                            (fun h => q10) (Tropic.fork q6 7 (fun h => Tropic.Op.sub q6 q16 (Scale.R.val q3)) fun h => Scale.R.val q3)) (Tropic.fork q6 9 (fun h => q16) (Tropic.fork q6 10 (fun h => q2)
                                                            fun h => Tropic.Step.cost q6 q17)))) (Tropic.fork q6 17 (Tropic.fork q6 14 (Tropic.fork q6 12 (fun h => q17) (Tropic.fork q6 13 (fun h => Tropic.Op.sub q6 |q2| q2) fun h => |q2|))
                           (Tropic.fork q6 15 (fun h => Tropic.Op.sub q6 |q2| q17) (Tropic.fork q6 16 (fun h => Tropic.Op.neg q6 q2) fun h => q11))) (Tropic.fork q6 20 (Tropic.fork q6 18 (fun h =>
                           Tropic.Op.sub q6 |q2| (Tropic.Op.neg q6 q2)) (Tropic.fork q6 19 (fun h => q15) fun h => q18)) (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 q16 q15) (Tropic.fork q6 22 (fun h => q19) fun h =>
                           Tropic.Op.sub q6 q16 q19)))) }
                         have q21 := Tropic.spot_intro q6 q20 3 (Tropic.Step.cost q6 q7) 15 rfl rfl
                         have q22 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) q7) (Q 509999999))
                         have q23 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
                         have q24 := @Nat.le_of_ble_eq_true (Nat.succ 502950000) 508000000 rfl
                         have q25 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q7 q8) (@Iff.refl _) (Q_gap q24)
                         let q26 := Tropic.Step.two q6
                         have q27 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) q7) (Q 509999999))
                         have q28 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) _ _ q21 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q25) q27
                         have q29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q21 q23) _ q28
                         have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q8 15 rfl rfl))) _ q29
                         have q32 := Tropic.spot_intro q6 q20 4 (Q 509999999) 15 rfl rfl
                         have q33 := @Nat.le_of_ble_eq_true (Nat.succ 508000000) 509999999 rfl
                         have q34 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 509999999) q8) (@Iff.refl _) (Q_gap q33)
                         have q35 := Tropic.Mag.weak _ _ _ q26 _ _ q32 _ _ (@Tropic.spot_intro q6 q20 5 _ 15 rfl rfl) (Tropic.Step.cost_lb q6 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q34) q27
                         have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q20 _ _ _ (@Tropic.spot_intro q6 q20 5 _ 15 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q22)) _ q35
                         have q37 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl))) _ q36
                         have q38 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) 15 rfl rfl
                         have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) _ _ q32 q34 q14 _ q37 q38
                         have q40 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q10 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                         have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 6 q10 15 rfl rfl) q40 q14 _ (@Tropic.Mag.weak q6 q20 _ _ q10 _
                           (Tropic.spot_intro q6 q20 6 q10 15 rfl rfl) q8 _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) (@tall _ qi1) q13 (@Tropic.Mag.leftMark q6 _ _ q7 (Tropic.Mag.leftMark _ _ _ _ q22)))
                           (@Tropic.checked q6 q20 _ 15 rfl rfl)
                         have q43 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q7 q8) => have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 2 q7 15 rfl rfl) q4 q14 _ q30
                           (@Tropic.checked q6 q20 _ 15 rfl rfl) :); have q42 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q39) q41 :); (Tropic.Mag.finish _ _ q42 :)
                         have q44 := Tropic.Op.impApp _ _ (@Scale.res_approx G certRadius) (Classical.byContradiction q43)
                         have q45 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 (certRadius - Scale.R.val q3)) (@Iff.refl _) q44
                         have q47 := Tropic.spot_intro q6 q20 0 (certRadius - Scale.R.val q3) 15 rfl rfl
                         have q48 := Tropic.spot_intro q6 q20 8 (Scale.R.val q3) 15 rfl rfl
                         have q49 := Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) (Tropic.Op.subRow q6 q7 (Scale.R.val q3))
                         have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 7 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 8 _ 15 rfl rfl) q16 _
                           (@Tropic.spot_intro q6 q20 9 q16 15 rfl rfl) (@Tropic.Op.subRow q6 q16 _))) _ q49
                         have q53 := Tropic.spot_intro q6 q20 16 (Tropic.Op.neg q6 q2) 15 rfl rfl
                         have q54 := Tropic.Lin.radd _ _ _ _ q53 _ _ (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 17 q11 15 rfl rfl) (Tropic.Op.negRow q6 q2)
                         have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 18 _ 15 rfl rfl) _ _ q53 _ _ (@Tropic.spot_intro q6 q20 14 _ 15 rfl rfl)
                           (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 15 _ 15 rfl rfl) q17 _ (@Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 14 _ 15 rfl rfl)
                           (@Tropic.Op.subRow q6 _ q17))
                         have q56 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55)
                         have q57 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q11)
                         have q58 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q20 17 q11 15 rfl rfl) q57
                         have q59 := Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.spot (Nat.pow 15 17)) q58
                         have q63 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q17 (Scale.v G))
                         have q66 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl)
                         have q67 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 q17 (Scale.v G)) _ q66
                         have q68 := Tropic.spot_intro q6 q20 11 (Tropic.Step.cost q6 q17) 15 rfl rfl
                         have q69 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q17 (Scale.v G))
                         have q70 := Tropic.Mag.marked _ _ _ _ _ q68 (Tropic.Mag.leftMark _ _ _ _ q69)
                         have q73 := fun (q71 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q11 q17) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q17 true q71)
                         have q74 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) _ _ q68 (Tropic.Step.cost_lb q6 q17) q73 q63
                         have q81 := Tropic.spot_intro q6 q20 15 (Tropic.Op.sub q6 |q2| q17) 15 rfl rfl
                         have q82 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 |q2| q17)) (Tropic.Op.leSub q6 (|q2|) q17) (note_range a)
                         have q84 := Tropic.Lin.ofGood _ _ true q2 false _ _ (@Tropic.spot_intro q6 q20 18 _ 15 rfl rfl) (Tropic.Op.maxY q6 q2 (Tropic.Op.neg q6 q2))
                         have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 13 _ 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) _ _
                           (@Tropic.spot_intro q6 q20 14 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q2))) _ (@Tropic.Lin.radd q6 q20 _ _ q81 q17 _ (Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 14 _ 15 rfl rfl)
                           (@Tropic.Op.subRow q6 _ q17))
                         have q89 := Tropic.spot_intro q6 q20 13 (Tropic.Op.sub q6 |q2| q2) 15 rfl rfl
                         have q90 := Tropic.Lin.ofGood _ _ true q2 false _ _ q89 (Tropic.Op.maxX q6 q2 (Tropic.Op.neg q6 q2))
                         have q91 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q88) (Tropic.Pack.spot (Nat.pow 15 13)) q90
                         have q103 := Tropic.Mag.marked _ _ _ _ _ q68 (Tropic.Mag.rootMark q6 q17)
                         have q104 := Tropic.Mag.plus _ _ _ _ q103 _ (@Tropic.Mag.weak q6 q20 q17 q26 q17 _ (Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) _ _ q68 (Tropic.Step.cost_lb q6 q17) q73 (@Tropic.Mag.twoMark q6 q17))
                         have q105 := Tropic.Mag.ofUnit _ _ q17 _ q66
                         have q108 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q19 _ (@Tropic.spot_intro q6 q20 22 q19 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) q11 _
                           (Tropic.spot_intro q6 q20 17 q11 15 rfl rfl) (@Tropic.Op.negRow q6 q15))) _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 23 _ 15 rfl rfl) q19 _ (@Tropic.spot_intro q6 q20 22 q19 15 rfl rfl) q16 _
                           (Tropic.spot_intro q6 q20 9 q16 15 rfl rfl) (@Tropic.Op.subRow q6 q16 q19))
                         have q109 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q11)
                         have q110 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q20 17 q11 15 rfl rfl) q109
                         have q111 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q108) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))) q110
                         have q117 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q18 _ (Tropic.spot_intro q6 q20 20 q18 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) q2 _
                           (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 q15)))
                         have q140 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q25 q14
                         have q222 := fun (q51 : Tropic.Promo q6 true q7 q16) => have q61 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q51) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) (@Scale.R.mod G (|Scale.res G q2|)) q61 (@Tropic.Mag.rightMark q6 _ q17 _ (@Tropic.Mag.rootMark q6 _)) :);
                           have q64 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 9 q16 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q51) (Tropic.Step.cmp_z _ _ _ _ q25) q63 :);
                           have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q25 q14 _ (Tropic.Mag.plus _ _ _ _ q62 _ q64)
                           (@Tropic.checked q6 q20 _ 15 rfl rfl) :); have q97 := (fun (q52 : ¬Tropic.Cmp q6 (Scale.v G) q2 q8) => have q79 := (fun (q60 : Tropic.Cmp q6 q26 q2 q17) => have q75 := (Tropic.Mag.plus _ _ _ _ q74 _
                           (@Tropic.Mag.weak q6 q20 _ q26 q2 _ (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) q17 _ (Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) q60 (@Tropic.Step.cmp_z q6 _ q2 q8 q52) q63) :);
                           have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q67 _ q70) _ q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) _ _
                           (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) q52 q14 _ q76 (@Tropic.checked q6 q20 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q77) :) :);
                           have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) q79 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q80
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q81 q82) :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 18)) q84 _ q83 :); have q93 := (fun
                           (q87 : ¬Tropic.Good q6 true true q2) => Tropic.Lin.finish q6 q20 true q2 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q83) 0 (@Tropic.checked q6 q20 _ 15 rfl rfl) q87 :); have q95 := (fun
                           (q86 : Tropic.Good q6 true false q2) => have q94 := (Tropic.Step.sign_zero _ _ q86 (Classical.byContradiction q93) :); (Tropic.Step.cmp_z _ _ _ _ q52 q94 :) :); (Tropic.Lin.finish q6 q20 true q2 false
                           (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16))
                           (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 18))
                           (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 12)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))))) (Tropic.Pack.spot (Nat.pow 15 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q85) 0 (@Tropic.checked q6 q20 _ 15 rfl rfl) q95 :) :); have q98 := (Tropic.Op.impApp _ _
                           (@Scale.res_approx G q2) (Classical.byContradiction q97) :); have q99 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q8 q18) (@Iff.refl _) q98 :); have q146 := (fun (q114 : Tropic.Promo q6 true q16 q15) =>
                           have q143 := (fun (q115 : Tropic.Cmp q6 q26 q7 q15) => have q120 := (Tropic.Step.promo_intro _ _ _ _ q115 (Tropic.Step.promo_sign _ _ _ _ q114) :); have q121 := (Tropic.Mag.weak _ _ _ q26 _ _
                           (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q120) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q6 q17) :);
                           have q122 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q120) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q133 := (fun (q118 : Tropic.Promo q6 true q15 q2) =>
                           have q123 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q118) q122 (Tropic.Mag.twoMark q6 q17) :);
                           have q124 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q118) q122 :); have q129 := (fun (q119 : Tropic.Cmp q6 q26 q2 q17) => have q125 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) q119 q124 (Tropic.Mag.twoMark q6 q17) :); have q126 := (Tropic.Mag.plus _ _ _ _ q121 _
                           (Tropic.Mag.plus _ _ _ _ q123 _ q125) :); have q127 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q105 _ q104) _ q126 :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q25 q14 _ q127 (@Tropic.checked q6 q20 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q128 :) :);
                           have q130 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q130
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q81 q82) :); (Tropic.Lin.finish q6 q20 true q2 true (Tropic.Pack.spot (Nat.pow 15 10))
                           (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot
                           (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))))
                           (Tropic.Lin.plus _ _ _ _ _ q91 _ q131) 0 (@Tropic.checked q6 q20 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q118) :) :); have q134 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) q133 :); have q138 := (fun (q116 : ¬Tropic.Promo q6 false q15 q18) => have q135 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 20 q18 15 rfl rfl) q116 :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q134 (Tropic.Pack.spot (Nat.pow 15 20)) q135 :);
                           (Tropic.Lin.finish q6 q20 true q15 true (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 20)) (Tropic.Pack.spot (Nat.pow 15 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.spot
                           (Nat.pow 15 20)))) (Tropic.Lin.plus _ _ _ _ _ q117 _ q136) 0 (@Tropic.checked q6 q20 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q120) :) :); have q139 := (Tropic.Step.promo_cmp _ _ _ _
                           (Classical.byContradiction q138) :); have q141 := (Tropic.Mag.plus _ _ _ _ q140 _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.weak q6 q20 _ q26 q7 _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q15 _
                           (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q120) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q20 _ q26 q15 _
                           (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q20 20 q18 15 rfl rfl) q139 q122 (@Tropic.Mag.twoMark q6 _))) :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 20 q18 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) q99 (Tropic.Step.cmp_link _ q26 _ _ q139 q122) _ q141 (@Tropic.checked q6 q20 _ 15 rfl rfl) :);
                           (Tropic.Mag.finish _ _ q142 :) :); have q144 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q114) q61 :); have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q143 q144 _ (@Tropic.Mag.plus q6 q20 q26 _ (@Tropic.Mag.weak q6 q20 q26 q26 q7 _
                           (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q20 9 q16 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q51) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rootMark q6 q26)) _
                           (@Tropic.Mag.weak q6 q20 q26 q26 q16 _ (Tropic.spot_intro q6 q20 9 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q114) q61 (@Tropic.Mag.rootMark q6 q26)))
                           (@Tropic.checked q6 q20 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q145 :) :); have q147 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) q146 :); have q152 := (fun
                           (q113 : ¬Tropic.Cmp q6 q26 q16 (Tropic.Op.sub q6 q16 q15)) => have q148 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q20 21 _ 15 rfl rfl) q113 :); have q149 := (Tropic.Lin.plus _ _ _ _
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 19))) q147 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 21))) q148 :); have q150 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q16 _
                           (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 21 _ 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q20 9 q16 15 rfl rfl)
                           (@Tropic.Op.subRow q6 q16 q15))) _ q149 :); (Tropic.Lin.finish q6 q20 true q16 true (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q6 q20 9 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 21)) (Tropic.Pack.spot (Nat.pow 15 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 15 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 21))))) q150 0 (@Tropic.checked q6 q20 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q51) :) :); have q153 := (Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction q152) q61 :); have q154 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q16 q19) true (Tropic.Op.maxComp q6 q15 q19 q153) :); have q155 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _
                           (@Tropic.spot_intro q6 q20 23 _ 15 rfl rfl) q154 :); have q158 := (fun (q107 : ¬Tropic.Promo q6 false q16 q15) => have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) q107 :); have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 19)) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 23))) q155 :);
                           (Tropic.Lin.finish q6 q20 true q16 true (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.spot_intro q6 q20 9 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 22)) (Tropic.Pack.spot (Nat.pow 15 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 23)) (Tropic.Pack.spot (Nat.pow 15 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))) (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 23))))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q156) 0 (@Tropic.checked q6 q20 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q51) :) :);
                           have q159 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q158) :); have q161 := (fun (q106 : ¬Tropic.Cmp q6 q26 q7 q15) => have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q106 (Tropic.Step.cmp_link _ q26 _ _ q159 q61) _ (@Tropic.Mag.plus q6 q20 q26 _ (@Tropic.Mag.weak q6 q20 q26 q26 q7 _
                           (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q16 _ (Tropic.spot_intro q6 q20 9 q16 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q51) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rootMark q6 q26)) _
                           (@Tropic.Mag.weak q6 q20 q26 q26 q16 _ (Tropic.spot_intro q6 q20 9 q16 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) q159 q61 (@Tropic.Mag.rootMark q6 q26)))
                           (@Tropic.checked q6 q20 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q160 :) :); have q162 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl)
                           (Classical.byContradiction q161) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q6 q17) :); have q181 := (fun (q101 : Tropic.Promo q6 false q15 q2) => have q163 := (Tropic.Mag.weak _ _ _ q26 _ _
                           (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q101) (Tropic.Step.cmp_link _ q26 _ _ q159 q61) (Tropic.Mag.twoMark q6 q17) :);
                           have q164 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q101) (Tropic.Step.cmp_link _ q26 _ _ q159 q61) :); have q169 := (fun (q102 : Tropic.Cmp q6 q26 q2 q17) =>
                           have q165 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) q102 q164 (Tropic.Mag.twoMark q6 q17) :);
                           have q166 := (Tropic.Mag.plus _ _ _ _ q162 _ (Tropic.Mag.plus _ _ _ _ q163 _ q165) :); have q167 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q105 _ q104) _ q166 :);
                           have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q25 q14 _ q167 (@Tropic.checked q6 q20 _ 15 rfl rfl) :);
                           (Tropic.Mag.finish _ _ q168 :) :); have q170 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 12))) q170 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q81 q82) :); have q172 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                           (Nat.pow 15 18)) q84 _ q171 :); have q176 := (fun (q174 : ¬Tropic.Good q6 true true q2) => Tropic.Lin.finish q6 q20 true q2 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl)
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))))
                           (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) (@Tropic.Lin.plus q6 q20 _ q2 _ q91 _ q171) 0
                           (@Tropic.checked q6 q20 _ 15 rfl rfl) q174 :); have q179 := (fun (q173 : Tropic.Good q6 true false q2) => have q177 := (Tropic.Step.sign_zero _ _ q173 (Classical.byContradiction q176) :);
                           (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q101) (Tropic.Step.cmp_link _ q26 _ _ q159 q61) q177 :) :); (Tropic.Lin.finish q6 q20 true q2 false (Tropic.Pack.spot (Nat.pow 15 10))
                           (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 16)) (Tropic.Pack.spot (Nat.pow 15 10)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 18)) (Tropic.Pack.spot (Nat.pow 15 16)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 15 14)))))) (Tropic.Pack.spot (Nat.pow 15 17))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 15)))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q172) 0 (@Tropic.checked q6 q20 _ 15 rfl rfl) q179 :) :); have q182 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) q181 :); have q213 := (fun (q187 : ¬Tropic.Good q6 true true q15) => have q191 := (Tropic.Step.promo_intro _ _ _ _ (Classical.byContradiction q161) q187 :);
                           have q192 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q191) (Tropic.Step.cmp_z _ _ _ _ q25)
                           (Tropic.Mag.twoMark q6 q17) :); have q193 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q191) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q204 := (fun (q189 : Tropic.Promo q6 true q15 q2) =>
                           have q194 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q189) q193 (Tropic.Mag.twoMark q6 q17) :);
                           have q195 := (Tropic.Step.cmp_link _ q26 _ _ (Tropic.Step.promo_cmp _ _ _ _ q189) q193 :); have q200 := (fun (q190 : Tropic.Cmp q6 q26 q2 q17) => have q196 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) q190 q195 (Tropic.Mag.twoMark q6 q17) :); have q197 := (Tropic.Mag.plus _ _ _ _ q192 _
                           (Tropic.Mag.plus _ _ _ _ q194 _ q196) :); have q198 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q105 _ q104) _ q197 :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q25 q14 _ q198 (@Tropic.checked q6 q20 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q199 :) :);
                           have q201 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 12 q17 15 rfl rfl) q200 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q201
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q81 q82) :); (Tropic.Lin.finish q6 q20 true q2 true (Tropic.Pack.spot (Nat.pow 15 10))
                           (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot
                           (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))))
                           (Tropic.Lin.plus _ _ _ _ _ q91 _ q202) 0 (@Tropic.checked q6 q20 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q189) :) :); have q205 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) q204 :); have q209 := (fun (q188 : ¬Tropic.Promo q6 false q15 q18) => have q206 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 20 q18 15 rfl rfl) q188 :); have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) q205 (Tropic.Pack.spot (Nat.pow 15 20)) q206 :);
                           (Tropic.Lin.finish q6 q20 true q15 true (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 15 20)) (Tropic.Pack.spot (Nat.pow 15 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.spot
                           (Nat.pow 15 20)))) (Tropic.Lin.plus _ _ _ _ _ q117 _ q207) 0 (@Tropic.checked q6 q20 _ 15 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q191) :) :); have q210 := (Tropic.Step.promo_cmp _ _ _ _
                           (Classical.byContradiction q209) :); have q211 := (Tropic.Mag.plus _ _ _ _ q140 _ (@Tropic.Mag.plus q6 q20 _ _ (@Tropic.Mag.weak q6 q20 _ q26 q7 _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q15 _
                           (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q191) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q20 _ q26 q15 _
                           (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q20 20 q18 15 rfl rfl) q210 q193 (@Tropic.Mag.twoMark q6 _))) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 20 q18 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) q99 (Tropic.Step.cmp_link _ q26 _ _ q210 q193) _ q211 (@Tropic.checked q6 q20 _ 15 rfl rfl) :);
                           (Tropic.Mag.finish _ _ q212 :) :); have q215 := (fun (q186 : Tropic.Good q6 true false q15) => have q214 := (Tropic.Step.sign_zero _ _ q186 (Classical.byContradiction q213) :);
                           (Tropic.Step.cmp_link _ q26 _ _ q159 q61 q214 :) :); have q217 := (fun (q100 : ¬Tropic.Promo q6 true q15 q18) => have q183 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                           (Tropic.spot_intro q6 q20 20 q18 15 rfl rfl) q100 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 10)) q182 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))) q183 :);
                           have q185 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q15 _ (@Tropic.Lin.radd q6 q20 q18 _ (Tropic.spot_intro q6 q20 20 q18 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) q2 _
                           (Tropic.spot_intro q6 q20 10 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 q15))) _ q184 :); (Tropic.Lin.finish q6 q20 true q15 false (Tropic.Pack.spot (Nat.pow 15 19)) (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl)
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Pack.spot (Nat.pow 15 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10)))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))))) q185 0 (@Tropic.checked q6 q20 _ 15 rfl rfl) q215 :) :); have q218 := (Tropic.Step.promo_cmp _ _ _ _
                           (Classical.byContradiction q217) :); have q219 := (Tropic.Step.cmp_link _ q26 _ _ q218 (Tropic.Step.cmp_link _ q26 _ _ q159 q61) :); have q220 := (Tropic.Mag.plus _ _ _ _ q140 _ (@Tropic.Mag.plus q6 q20 _ _
                           (@Tropic.Mag.weak q6 q20 _ q26 q7 _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) (Classical.byContradiction q161) (Tropic.Step.cmp_z _ _ _ _ q25)
                           (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 q20 _ q26 q15 _ (Tropic.spot_intro q6 q20 19 q15 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q20 20 q18 15 rfl rfl) q218 (Tropic.Step.cmp_link _ q26 _ _ q159 q61)
                           (@Tropic.Mag.twoMark q6 _))) :); have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 20 q18 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) q99 q219 _ q220
                           (@Tropic.checked q6 q20 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q221 :)
                         have q223 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q20 9 q16 15 rfl rfl) q222
                         have q224 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q223
                         have q234 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q20 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q14
                         have q237 := fun (q1 : ¬|Scale.res G q2| ≤ q3) => have q227 := (fun (q225 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q16 (Scale.R.val q3))) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q3) (@Iff.mpr _ _
                           (@Tropic.Op.leSub q6 q16 _) (@Tropic.Step.sign_cover q6 _ q225))) :); have q228 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q20 7 _ 15 rfl rfl) (Classical.byContradiction q227) :);
                           have q231 := (fun (q46 : ¬Tropic.Promo q6 true q7 (certRadius - Scale.R.val q3)) => have q229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 7)) q228 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q47 q46) :); (Tropic.Lin.finish q6 q20 true q7 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q224 _ q229) 0 (@Tropic.checked q6 q20 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q11 q7)
                           (@And.left _ _ (@Q_large _))) :) :); have q232 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q231) :); have q233 := (Tropic.Step.cmp_link _ q26 _ _ q232 (Tropic.Step.cmp_z _ _ _ _ q25) :);
                           have q235 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q6 q20 2 q7 15 rfl rfl) _ _ q47 q232 (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                           have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q45 q233 _ (Tropic.Mag.plus _ _ _ _ q234 _ q235)
                           (@Tropic.checked q6 q20 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q236 :)
                         exact Classical.byContradiction q237)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1
                                                                     let q2 := sound G a
                                                                     let q3 := |q2 - q2|
                                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                     let q7 := Q 508500000
                                                                     let q8 := q7⁻¹
                                                                     let q9 := Tropic.Step.one q6
                                                                     let q11 := Slack 600000000
                                                                     let q12 := Tropic.Step.zero q6
                                                                     have q14 := fun (q10 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q12 q11) (@And.left _ _ (@Slack_growth _))
                                                                       (Tropic.Step.of_zero q6 q11 true q10)
                                                                     have q15 := Tropic.Step.cmp_link q6 (Scale.v G) q11 q9 (@tall _ qi1) q14
                                                                     let q16 := Scale.R.val (Scale.res G step)
                                                                     let q17 := |Scale.R.val (q2 - q2)|
                                                                     let q18 := Tropic.Op.sub q6 q17 q16
                                                                     let q19 := Tropic.Op.sub q6 q17 (Tropic.Op.neg q6 (Scale.R.val q2 - Scale.R.val q2))
                                                                     let q20 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => step - q16) (Tropic.fork q6 1 (fun h => q9) fun h =>
                                                                                                        q18)) (Tropic.fork q6 3 (fun h => q8) (Tropic.fork q6 4 (fun h => q7) fun h => q16))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q17)
                                                                       (Tropic.fork q6 7 (fun h => Scale.R.val q2 - Scale.R.val q2) fun h => Scale.R.val q2)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Op.neg q6
                                                                       (Scale.R.val q2 - Scale.R.val q2)) fun h => q12) (Tropic.fork q6 11 (fun h => q19) fun h => Tropic.Op.sub q6 q17 (Scale.R.val q2 - Scale.R.val q2)))) }
                                                                     have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q20 1 q9 19 rfl rfl)
                                                                     have q22 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q21) 2
                                                                     have q27 := fun (q23 : Tropic.Good q6 false false q7) => have q24 := (Iff.mpr (Tropic.Step.inv_good q6 q7 q8 rfl false false) q23 :); have q25 := (Iff.mp
                                                                       (Tropic.Step.inv_good q6 q7 q8 rfl true true) (Tropic.Step.of_zero q6 q8 true q24) :);
                                                                       (@Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q12 q7) (@And.left _ _ (@Q_large _)) q25 :)
                                                                     have q28 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q20 4 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q20 3 q8 19 rfl rfl) rfl q27
                                                                     have q29 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q28)
                                                                     have q30 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q20 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q20 4 q7 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                       (@And.right _ _ (@Q_large _))) q15
                                                                     have q31 := Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q29 _ q30)
                                                                     have q33 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q8 q9) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q9 19 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q6 _ 3 q8 19 rfl rfl) q4 q15 _ q31 (@Tropic.checked q6 q20 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :)
                                                                     have q34 := Tropic.Op.impApp _ _ (@Scale.res_approx G step) (Classical.byContradiction q33)
                                                                     have q35 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q9 (step - q16)) (@Iff.refl _) q34
                                                                     have q37 := Tropic.spot_intro q6 q20 0 (step - q16) 19 rfl rfl
                                                                     have q38 := Tropic.Lin.radd _ _ _ _ q37 _ _ (Tropic.spot_intro q6 q20 5 q16 19 rfl rfl) _ _ (Tropic.spot_intro q6 q20 3 q8 19 rfl rfl) (Tropic.Op.subRow q6 q8 q16)
                                                                     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q18 _ (Tropic.spot_intro q6 q20 2 q18 19 rfl rfl) q16 _
                                                                       (@Tropic.spot_intro q6 q20 5 q16 19 rfl rfl) q17 _ (@Tropic.spot_intro q6 q20 6 q17 19 rfl rfl) (@Tropic.Op.subRow q6 q17 q16))) _ q38
                                                                     have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 9 _ 19 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q6 q20 7 _ 19 rfl rfl) q12 _ (@Tropic.spot_intro q6 q20 10 q12 19 rfl rfl) (@Tropic.Op.negRow q6 _))) _ (@Tropic.Lin.radd q6 q20 q19 _
                                                                       (@Tropic.spot_intro q6 q20 11 q19 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 9 _ 19 rfl rfl) q17 _ (Tropic.spot_intro q6 q20 6 q17 19 rfl rfl)
                                                                       (@Tropic.Op.subRow q6 q17 _))
                                                                     have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 8 _ 19 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q6 q20 8 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ _)) _ q42
                                                                     have q44 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q12)
                                                                     have q45 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q20 10 q12 19 rfl rfl) q44
                                                                     have q47 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 7 _ 19 rfl rfl) _ _
                                                                       (@Tropic.spot_intro q6 q20 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 8 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ _))) 2
                                                                     have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 9 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 7 _ 19 rfl rfl) q12 _
                                                                       (Tropic.spot_intro q6 q20 10 q12 19 rfl rfl) (@Tropic.Op.negRow q6 _))
                                                                     have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 12 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 7 _ 19 rfl rfl) q17 _
                                                                       (Tropic.spot_intro q6 q20 6 q17 19 rfl rfl) (@Tropic.Op.subRow q6 q17 _)) _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q19 _
                                                                       (Tropic.spot_intro q6 q20 11 q19 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 9 _ 19 rfl rfl) q17 _ (Tropic.spot_intro q6 q20 6 q17 19 rfl rfl)
                                                                       (@Tropic.Op.subRow q6 q17 _)))
                                                                     have q50 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q49)
                                                                     have q51 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q12)
                                                                     have q52 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q20 10 q12 19 rfl rfl) q51
                                                                     have q60 := fun (q46 : ¬Tropic.Good q6 true true q19) => have q55 := (fun (q53 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q17 (Scale.R.val q2 - Scale.R.val q2))) =>
                                                                       have q54 := (Tropic.Step.of_zero _ q19 true (@Tropic.Op.maxComp q6 _ _ q53) :); (q46 q54 :) :); have q56 := (Tropic.Step.of_zero _ _ true
                                                                       (Classical.byContradiction q55) :); have q57 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q6 q20 12 _ 19 rfl rfl) q56 :);
                                                                       have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q57 :);
                                                                       (Tropic.Lin.finish q6 q20 true q19 true (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.spot_intro q6 q20 11 q19 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot
                                                                          (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11))
                                                                          (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap
                                                                          (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q58) 0 (@Tropic.checked q6 q20 _ 19 rfl rfl) q46 :)
                                                                     have q61 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q20 11 q19 19 rfl rfl) (Classical.byContradiction q60)
                                                                     have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q61
                                                                     have q63 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q43) _ q62
                                                                     have q65 := fun (q41 : ¬Tropic.Good q6 true true q17) => Tropic.Lin.finish q6 q20 true q17 true (Tropic.Pack.spot (Nat.pow 19 6))
                                                                       (Tropic.spot_intro q6 q20 6 q17 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot
                                                                       (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) q63 0 (@Tropic.checked q6 q20 _ 19 rfl rfl) q41
                                                                     have q67 := fun (q40 : Tropic.Promo q6 true q18 q17) => Tropic.Step.promo_sign _ _ _ _ q40 (Classical.byContradiction q65)
                                                                     have q68 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q20 6 q17 19 rfl rfl) q67
                                                                     have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q68
                                                                     have q72 := fun (q70 : ¬Tropic.Good q6 true false q8) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q12 q7) (@And.left _ _ (@Q_large _))
                                                                       (@Iff.mp _ _ (Tropic.Step.inv_good q6 q7 q8 rfl true true) (@Tropic.Step.sign_cover q6 q8 q70))
                                                                     have q73 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q20 3 q8 19 rfl rfl) (Classical.byContradiction q72)
                                                                     let q82 := Scale.R.val q3
                                                                     have q99 := fun (q1 : ¬q3 ≤ Scale.res G step) => have q77 := (fun (q75 : Tropic.Good q6 true true q18) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 _) (@Iff.mpr _ _
                                                                       (@Tropic.Op.leSub q6 q17 q16) q75)) :); have q79 := (fun (q36 : ¬Tropic.Promo q6 true q18 (step - q16)) => have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                       (Nat.pow 19 3)) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q36) :); (Tropic.Lin.finish q6 q20 true q18 true
                                                                       (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q6 q20 2 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))
                                                                       (Tropic.Lin.plus _ _ _ _ _ q69 _ q74) 0 (@Tropic.checked q6 q20 _ 19 rfl rfl) q77 :) :); have q80 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79) :);
                                                                       have q85 := (fun (q81 : Tropic.Good q6 false false q18) => have q83 := (@Iff.mpr (q82 ≤ q16) (Tropic.Good q6 true true q18) (Tropic.Op.leSub q6 q17 q16)
                                                                       (Tropic.Step.of_zero _ _ true q81) :); (q1 (Iff.mpr (@RTrop.le G q3 (Scale.res G step)) q83) :) :); have q86 := (Tropic.Step.cmp_link _
                                                                       (Tropic.Step.two q6) _ _ q80 q85 :); have q92 := (fun (q88 : q82 = q16) => have q89 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q17 q16) q88) :);
                                                                       have q90 := (@Iff.mpr (q82 ≤ q16) (Tropic.Good q6 true true q18) (Tropic.Op.leSub q6 q17 q16) q89 :); (q1 (Iff.mpr (@RTrop.le G q3 (Scale.res G step)) q90) :) :);
                                                                       have q93 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 (Scale.res G step)) (Iff.mpr (@Iff.refl _) q92) :); have q95 := (fun (q87 : ¬Tropic.Cmp q6 (Scale.v G) q9 q18) =>
                                                                       @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q82 - q16)) (@Iff.refl _) q93 (@Iff.mpr _ _ (@Iff.refl _) q87) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                       (Tropic.spot_intro q6 q20 1 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 q18 19 rfl rfl) (Classical.byContradiction q95) q15 (Tropic.Mag.rootMark q6 (Scale.v G)) :);
                                                                       have q97 := (Tropic.Mag.weak _ _ _ (Tropic.Step.two q6) _ _ (Tropic.spot_intro q6 q20 2 q18 19 rfl rfl) _ _ q37 q80 q85 (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                                       have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q35 q86 _
                                                                       (Tropic.Mag.plus _ _ _ _ q96 _ q97) (@Tropic.checked q6 q20 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :)
                                                                     exact Classical.byContradiction q99)) _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (report (printed c) b a g v w / dim V)
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.two q5
   let q7 := q2 - ideal b a v w
   let q8 := Scale.R.val (report (exactSheet c) b a g v w / dim V)
   let q9 := Tropic.Step.one q5
   have q10 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8 - q2) (Tropic.fork q5 1 (fun h => q9) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => ideal b a v w) fun h => q2)
     (Tropic.fork q5 5 (fun h => q8 - ideal b a v w) fun h => q8)) }) 5 (q8 - ideal b a v w) 13 rfl rfl
   have q11 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8 - q2) (Tropic.fork q5 1 (fun h => q9) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => ideal b a v w) fun h => q2)
     (Tropic.fork q5 5 (fun h => q8 - ideal b a v w) fun h => q8)) }) 3 (ideal b a v w) 13 rfl rfl
   have q12 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8 - q2) (Tropic.fork q5 1 (fun h => q9) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => ideal b a v w) fun h => q2)
     (Tropic.fork q5 5 (fun h => q8 - ideal b a v w) fun h => q8)) }) 6 q8 13 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q5 q8 (ideal b a v w))
   have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 0 _ 13 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 4 q2 13 rfl rfl) q8 _ q12 (@Tropic.Op.subRow q5 q8 q2))
   have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ q7 _ (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 13 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 4 q2 13 rfl rfl)
     (@Tropic.Op.subRow q5 q2 _))) _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
   let q20 := Slack 600000000
   have q22 := fun (q19 : Tropic.Good q5 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q5 true true q20) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q20) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q5 q20 true q19)
   have q23 := Tropic.Step.cmp_link q5 (Scale.v G) q20 q9 (@tall _ qi1) q22
   have q27 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8 - q2) (Tropic.fork q5 1 (fun h => q9) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => ideal b a v w) fun h => q2)
     (Tropic.fork q5 5 (fun h => q8 - ideal b a v w) fun h => q8)) }) 0 (q8 - q2) 13 rfl rfl
   have q33 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8 - q2) (Tropic.fork q5 1 (fun h => q9) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => ideal b a v w) fun h => q2)
     (Tropic.fork q5 5 (fun h => q8 - ideal b a v w) fun h => q8)) }) 1 q9 13 rfl rfl
   have q34 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v accuracy) q9 (q8 - q2)) (@Iff.refl _) h
   have q36 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8 - q2) (Tropic.fork q5 1 (fun h => q9) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => ideal b a v w) fun h => q2)
     (Tropic.fork q5 5 (fun h => q8 - ideal b a v w) fun h => q8)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q38 := fun (q1 : ¬AlmostEq (Scale.v accuracy) q2 (ideal b a v w)) => have q18 := (fun (q17 : ¬Tropic.Cmp q5 (Scale.v accuracy) q9 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q18) q23 :); have q26 := (fun (q16 : Tropic.Cmp q5 q6 q7 (q8 - ideal b a v w)) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q5 _ 1 q9 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@exact_good p G k C V c b g v w ok a)) (Tropic.Step.cmp_link _ _ _ _ q16 q24) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ _ q9 _ (@Tropic.spot_intro q5 _ 1 q9 13 rfl rfl) q7 _ (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl)
     (Classical.byContradiction q18) q23 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q6 q7 _ (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) _ _ q10 q16 q24 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 _ _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ q25 :) :); have q31 := (fun (q3 : ¬Tropic.Cmp q5 q6 q7 (q8 - q2)) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q10 q26)
     (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q27 q3) :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q15) _ q28 :); (Tropic.Lin.finish q5
     ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q8 - q2) (Tropic.fork q5 1 (fun h => q9) fun h => q7)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => ideal b a v w) fun h => q2) (Tropic.fork q5 5 (fun h =>
     q8 - ideal b a v w) fun h => q8)) }) false q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 0)))) q29 0 (@Tropic.checked q5 _ _ 13 rfl rfl) q24 :) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q31) q24 :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ q9 _ q33 q7 _ (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) (Classical.byContradiction q18) q23 (@Tropic.Mag.rootMark q5 _)) _
     (@Tropic.Mag.weak q5 _ _ q6 q7 _ (@Tropic.spot_intro q5 _ 2 q7 13 rfl rfl) _ _ q27 (Classical.byContradiction q31) q24 (@Tropic.Mag.twoMark q5 _)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q33 q34 q32 _ q35 q36 :);
     (Tropic.Mag.finish _ _ q37 :)
   exact Classical.byContradiction q38)

theorem printed_charge (c : Full p V) (pos : 0 < V.dim) (b a g v w) :
    charge (printed c) b a g v w ≤ 0 := by
  unfold charge
  split
  next ok =>
    rw [sub_nonpos, ← div_le_one pos, mul_div_assoc,
      ← abs_of_pos pos, ← abs_div]
    unfold defect
    rw [sub_div,mul_div_cancel_right₀ _ pos.ne']
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := report (printed c) b a g v w / dim V
     let q3 := ideal b a v w
     let q4 := Scale.res G q3
     let q5 := q2 - q4
     let q6 := |q5|
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Q 502925000
     let q11 := Tropic.Step.one q9
     let q12 := Slack 600000000
     have q13 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 509999999) q12 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
     have q14 := @Nat.le_of_ble_eq_true (Nat.succ 502925000) 503000000 rfl
     have q15 := @Iff.mp _ (¬Tropic.Cmp q9 q10 (Q 503000000) q11) (@Iff.refl _) (Q_gap q14)
     have q16 := Tropic.Step.cmp_link q9 (Scale.v accuracy) (Q 503000000) q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
     let q18 := Tropic.Step.zero q9
     have q20 := fun (q17 : Tropic.Good q9 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q9 true true q12) (Tropic.Op.ltNot q9 q18 q12) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q9 q12 true q17)
     have q21 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Q 509999999) (Scale.v G)) q10) (Q 503000000))
     have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
     let q23 := Scale.R.val q2
     let q24 := q23 - Scale.R.val q4
     let q25 := Tropic.Op.neg q9 q24
     let q26 := |Scale.R.val q5|
     let q27 := q23 - q3
     let q28 := q3 - Scale.R.val q4
     let q29 := Scale.R.val (Scale.res G price)
     let q30 := q29 * Scale.R.val q6
     let q31 := price - q29
     let q32 := Tropic.Step.cost q9 (Scale.v accuracy)
     have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q34 : (Tropic.Basis q9) := { base := 21, env := Tropic.fork q9 12 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q24) (Tropic.fork q9 1 (fun h => Scale.R.val q4) fun h => Scale.R.val (report
                                        (printed c) b a g v w) / Scale.R.val (dim V))) (Tropic.fork q9 3 (fun h => q25) (Tropic.fork q9 4 (fun h => q18) fun h => Tropic.Op.sub q9 q26 q25))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => q26)
                                        (Tropic.fork q9 7 (fun h => q27) fun h => q3)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => q28) fun h => Tropic.Op.sub q9 q26 q24) (Tropic.fork q9 11 (fun h => Tropic.Op.sub q9 q30 q11) fun h =>
                                        q11)))) (Tropic.fork q9 19 (Tropic.fork q9 15 (Tropic.fork q9 13 (fun h => q30) (Tropic.fork q9 14 (fun h => q29) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 17 (Tropic.fork q9 16 (fun h =>
       q10) fun h => Q 503000000) (Tropic.fork q9 18 (fun h => q31) fun h => q12))) (Tropic.fork q9 22 (Tropic.fork q9 20 (fun h => Tropic.Step.cost q9 (Q 503000000)) (Tropic.fork q9 21 (fun h => Q 509999999) fun h => Tropic.Step.cost q9
       (Q 509999999))) (Tropic.fork q9 24 (Tropic.fork q9 23 (fun h => q32) fun h => Scale.v accuracy) (Tropic.fork q9 25 (fun h => 2) fun h => Tropic.Op.sub q9 2 (Scale.v accuracy))))) }
     have q35 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q34 19 q12 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@tall _ qi1) q20 (Tropic.Mag.rightMark _ _ _ _ q22)
     have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 12 q11 21 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 19 _ 21 rfl rfl) q13 q16 _ q35 (@Tropic.checked q9 q34 _ 21 rfl rfl)
     have q39 := fun (q37 : Tropic.Good q9 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 q18 q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q10 true q37)
     let q40 := Tropic.Step.two q9
     have q41 := Tropic.spot_intro q9 q34 15 (Tropic.Step.cost q9 q10) 21 rfl rfl
     have q42 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Q 509999999) (Scale.v G)) q10) (Q 503000000))
     have q43 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q9 q10) q39 q42
     have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q34 _ q10 _ (@Tropic.spot_intro q9 q34 15 _ 21 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q10 (Tropic.Mag.leftMark _ _ _ _ q21))) _ q43
     have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q34 _ _ (@Tropic.Mag.ofOne q9 q34 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl))) _ q44
     have q47 := Tropic.spot_intro q9 q34 17 (Q 503000000) 21 rfl rfl
     have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q34 _ _ (@Tropic.Mag.ofOne q9 q34 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl))) _ (@Tropic.Mag.plus q9 q34 _ _ (@Tropic.Mag.marked q9 q34 _ _ _
       (@Tropic.spot_intro q9 q34 20 _ 21 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ _ q21)) _ (@Tropic.Mag.weak q9 q34 _ q40 _ _ q47 _ _ (@Tropic.spot_intro q9 q34 20 _ 21 rfl rfl) (@Tropic.Step.cost_lb q9 _)
       (Tropic.Step.cmp_z _ _ _ _ q15) q42))
     have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) _ _ q47 q15 q16 _ q48 (@Tropic.checked q9 q34 _ 21 rfl rfl)
     have q51 := Tropic.spot_intro q9 q34 21 (Q 509999999) 21 rfl rfl
     have q52 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509999999 rfl
     have q53 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 503000000) (Q 509999999) q11) (@Iff.refl _) (Q_gap q52)
     have q54 := Tropic.Mag.weak _ _ _ q40 _ _ q51 _ _ (@Tropic.spot_intro q9 q34 22 _ 21 rfl rfl) (Tropic.Step.cost_lb q9 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q53) q42
     have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q34 _ _ _ (@Tropic.spot_intro q9 q34 22 _ 21 rfl rfl) (@Tropic.Mag.leftMark q9 _ _ _ q22)) _ q54
     have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q34 _ _ (@Tropic.Mag.ofOne q9 q34 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl))) _ q55
     have q57 := Tropic.checked q9 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 22))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21))))))) 21 rfl rfl
     have q58 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) _ _ q51 q53 q16 _ q56 q57
     have q60 := fun (q7 : ¬Tropic.Cmp q9 (Scale.v G) q10 q11) => have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) q7 q16 _ q45
       (@Tropic.checked q9 q34 _ 21 rfl rfl) :); have q50 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q46) q49 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q58) :)
     have q61 := Tropic.Op.impApp _ _ (@Scale.res_approx G price) (Classical.byContradiction q60)
     have q62 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q11 q31) (@Iff.refl _) q61
     have q64 := Tropic.Lin.ofZero _ _ true q29 _ (@Tropic.Lin.rzNeg q9 q34 _ (@Tropic.Lin.radd q9 q34 q31 _ (@Tropic.spot_intro q9 q34 18 q31 21 rfl rfl) q29 _ (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q10 _
       (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) (@Tropic.Op.subRow q9 q10 q29)))
     have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q34 q24 _ (@Tropic.spot_intro q9 q34 0 q24 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q34 1 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q34 2 _ 21 rfl rfl) (@Tropic.Op.subRow q9 _ _)) _
       (@Tropic.Lin.rzNeg q9 q34 _ (@Tropic.Lin.radd q9 q34 q25 _ (@Tropic.spot_intro q9 q34 3 q25 21 rfl rfl) q24 _ (@Tropic.spot_intro q9 q34 0 q24 21 rfl rfl) q18 _ (@Tropic.spot_intro q9 q34 4 q18 21 rfl rfl)
       (@Tropic.Op.negRow q9 q24)))
     have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q34 _ (@Tropic.Lin.radd q9 q34 q27 _ (Tropic.spot_intro q9 q34 7 q27 21 rfl rfl) q3 _ (@Tropic.spot_intro q9 q34 8 q3 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q34 2 _ 21 rfl rfl)
       (@Tropic.Op.subRow q9 _ q3))) _ (@Tropic.Lin.rzNeg q9 q34 _ (@Tropic.Lin.radd q9 q34 q28 _ (@Tropic.spot_intro q9 q34 9 q28 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q34 1 _ 21 rfl rfl) q3 _ (@Tropic.spot_intro q9 q34 8 q3 21 rfl rfl)
       (@Tropic.Op.subRow q9 q3 _)))
     have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q34 _ _ (@Tropic.spot_intro q9 q34 5 _ 21 rfl rfl) q25 _ (@Tropic.spot_intro q9 q34 3 q25 21 rfl rfl) q26 _ (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl)
       (@Tropic.Op.subRow q9 q26 q25)) _ q68
     have q70 := Tropic.Lin.ofZero _ _ true q26 _ (Tropic.Lin.rzPlus _ _ _ q67 _ q69)
     have q71 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q18)
     have q72 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q9 q34 4 q18 21 rfl rfl) q71
     have q73 := Tropic.Lin.plus _ _ _ _ _ q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q72
     have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q34 q24 _ (@Tropic.spot_intro q9 q34 0 q24 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q34 1 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q34 2 _ 21 rfl rfl) (@Tropic.Op.subRow q9 _ _)) _
       (@Tropic.Lin.rzNeg q9 q34 _ (@Tropic.Lin.radd q9 q34 _ _ (@Tropic.spot_intro q9 q34 10 _ 21 rfl rfl) q24 _ (@Tropic.spot_intro q9 q34 0 q24 21 rfl rfl) q26 _ (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl)
       (@Tropic.Op.subRow q9 q26 q24)))
     have q76 := Tropic.Lin.ofZero _ _ false q26 _ (Tropic.Lin.rzPlus _ _ _ q75 _ q68)
     have q84 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzNeg q9 q34 _ (@Tropic.Lin.radd q9 q34 _ _ (@Tropic.spot_intro q9 q34 11 _ 21 rfl rfl) q11 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q30 _
       (@Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) (@Tropic.Op.subRow q9 q30 q11)))
     have q96 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Scale.v accuracy) q10)
     have q97 := Tropic.Mag.marked _ _ _ _ _ q41 (Tropic.Mag.rightMark _ _ _ _ q96)
     have q98 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Scale.v accuracy) q10)
     have q99 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q9 q10) q39 q98
     have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) _ _ q47 q15 q16 _ (@Tropic.Mag.weak q9 q34 _ _ _ _ q47 q11 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@And.right _ _ (@QS_cmp _))
       (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.leftMark q9 _ _ q10 q96)) (@Tropic.checked q9 q34 _ 21 rfl rfl)
     have q118 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q16
     have q121 := fun (q116 : Tropic.Promo q9 true q10 q31) => have q117 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q116) q39 :); have q119 := (Tropic.Mag.weak _ _ _ q40 _ _
       (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 18 q31 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q116) q39 (Tropic.Mag.twoMark q9 (Scale.v G)) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q34 18 q31 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q62 q117 _ (Tropic.Mag.plus _ _ _ _ q118 _ q119) (@Tropic.checked q9 q34 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :)
     have q122 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q34 18 q31 21 rfl rfl) q121
     have q126 := fun (q114 : ¬Tropic.Promo q9 true q10 q29) => have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q114 :); have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 14))) q115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q34 _ q10 _ (@Tropic.Lin.radd q9 q34 q31 _
       (Tropic.spot_intro q9 q34 18 q31 21 rfl rfl) q29 _ (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q10 _ (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) (@Tropic.Op.subRow q9 q10 q29))) _ q123 :);
       (Tropic.Lin.finish q9 q34 true q10 true (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot
          (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))))) q124 0
          (@Tropic.checked q9 q34 _ 21 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q18 q10) (@And.left _ _ (@Q_large _))) :)
     have q127 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q126)
     have q131 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl)
     have q132 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q131)
     have q141 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Q 509999999) (Scale.v G)) (Q 503000000))
     have q142 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q141)
     have q143 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q34 19 q12 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@tall _ qi1) q20 q142
     have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 19 q12 21 rfl rfl) q13 q16 _ q143 (@Tropic.checked q9 q34 _ 21 rfl rfl)
     have q145 := Tropic.spot_intro q9 q34 24 (Scale.v accuracy) 21 rfl rfl
     have q147 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q131)
     have q150 := fun (q148 : Tropic.Good q9 false false q32) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q148)
     have q155 := fun (q146 : Tropic.Cmp q9 q40 q32 q11) => have q151 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q34 23 q32 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q146 q150 (Tropic.Mag.twoMark q9 q10) :);
       have q152 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q34 23 q32 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q147 _ q151) (@Tropic.checked q9 q34 _ 21 rfl rfl) :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _
       (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15) q152 :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) _ _ q47 q15 q16 _ q153
       (@Tropic.checked q9 q34 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q154 :)
     have q156 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Q 509999999) (Scale.v G)) (Q 503000000))
     have q157 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q9 q34 23 q32 21 rfl rfl) _ _ q145 (Tropic.Step.cost_ub _ _ q155) q150 q156
     have q159 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q9 q34 _ (@Tropic.Lin.rscale q9 q34 _ _ (@Tropic.spot_intro q9 q34 25 _ 21 rfl rfl) q11 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) 1 2 (@Tropic.Op.castRow q9 2)) _
       (@Tropic.Lin.radd q9 q34 _ _ (@Tropic.spot_intro q9 q34 26 _ 21 rfl rfl) _ _ q145 _ _ (@Tropic.spot_intro q9 q34 25 _ 21 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
     have q160 := Tropic.spot_intro q9 q34 26 (Tropic.Op.sub q9 2 (Scale.v accuracy)) 21 rfl rfl
     have q161 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 2 (Scale.v accuracy))) (Tropic.Op.leSub q9 2 (Scale.v accuracy)) (Scale.two_le (QS 503000000))
     have q164 := fun (q158 : ¬Tropic.Promo q9 true q11 (Scale.v accuracy)) => have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q145 q158) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 26))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q160 q161) :); (Tropic.Lin.finish q9 q34 true q11 true (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 21 12)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 26)) (Tropic.Pack.spot
                                                                                                (Nat.pow 21 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 21 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 26))))) (Tropic.Lin.plus _ _ _ _ _ q159 _ q162) 1
                                                                                                (@Tropic.checked q9 q34 _ 21 rfl rfl) (Tropic.Step.pos_one q9) :)
     have q165 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q164)
     have q166 := Tropic.Mag.weak _ _ _ _ _ _ q145 _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q40 _ _ q165 q16) (@Tropic.Mag.rightMark q9 _ _ _ q141)
     have q167 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q34 _ _ (Tropic.Mag.negUnit _ _ _ q131)) _ (Tropic.Mag.plus _ _ _ _ q157 _ q166)
     have q168 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q34 23 q32 21 rfl rfl) _ q167 (@Tropic.checked q9 q34 _ 21 rfl rfl)
     have q171 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q34 _ _ q131) _ (@Tropic.Mag.plus q9 q34 _ _ (@Tropic.Mag.marked q9 q34 _ _ _ (@Tropic.spot_intro q9 q34 22 _ 21 rfl rfl) (@Tropic.Mag.leftMark q9 _ _ _
       (Tropic.Mag.leftMark _ _ _ _ q141))) _ (@Tropic.Mag.weak q9 q34 _ q40 _ _ q51 _ _ (@Tropic.spot_intro q9 q34 22 _ 21 rfl rfl) (Tropic.Step.cost_lb q9 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q53) q156))
     have q172 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) _ _ q51 q53 q16 _ q171 q57
     have q174 := fun (q140 : ¬Tropic.Cmp q9 (Scale.v G) q3 q11) => have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q34 8 q3 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@ideal_mod p b a v w)
       (Tropic.Step.cmp_z _ _ _ _ q140) q168 :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 8 q3 21 rfl rfl) q140 q16 _ q169
       (@Tropic.checked q9 q34 _ 21 rfl rfl) :); have q173 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q144 q170) q172 :); (Tropic.Mag.finish _ _ q173 :)
     have q175 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q174)
     have q176 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v G) q11 q28) (@Iff.refl _) q175
     have q200 := fun (q198 : ¬Tropic.Good q9 true false q29) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q126) (Tropic.Step.sign_cover _ _ q198)
     have q220 := Tropic.checked q9 q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 12))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 21 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))))))) 21 rfl rfl
     have q222 := fun (q1 : ¬Scale.res G price * q6 ≤ 1) => have q88 := (fun (q86 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q30 q11)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q30 q11)
       (@Tropic.Step.sign_cover q9 _ q86))) :); have q89 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q9 q34 11 _ 21 rfl rfl) (Classical.byContradiction q88) :); have q92 := (fun (q83 : ¬Tropic.Promo q9 true q11 q30) =>
       have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) q83 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q85 (Tropic.Pack.spot
       (Nat.pow 21 11)) q89 :); (Tropic.Lin.finish q9 q34 true q11 true (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.spot
       (Nat.pow 21 11)))) (Tropic.Lin.plus _ _ _ _ _ q84 _ q90) 0 (@Tropic.checked q9 q34 _ 21 rfl rfl) (Tropic.Step.pos_one q9) :) :); have q93 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92) :); have q95 := (fun
       (q82 : Tropic.Good q9 false false q26) => Tropic.Step.cmp_link _ q40 _ _ q93 q16 (Tropic.Step.prod_right q9 q29 q26 q30 rfl q82) :); have q100 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q34 _ _ (@Tropic.Mag.ofMul q9 q34 q29 _
       (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q26 _ (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) q30 _ (Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q40 q11 q30 q93 q16))) _
       (Tropic.Mag.plus _ _ _ _ q97 _ q99) :); have q103 := (fun (q101 : Tropic.Good q9 false false q29) => Tropic.Step.cmp_link _ q40 _ _ q93 q16 (Tropic.Step.prod_left q9 q29 q26 q30 rfl q101) :); have q137 := (fun
       (q79 : Tropic.Cmp q9 q40 q26 q27) => have q110 := (fun (q81 : Tropic.Cmp q9 q40 q29 q10) => have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) _ _
       (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) q81 q103 q98 :); have q105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q34 _ q40 q26 _ (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) q27 _
       (Tropic.spot_intro q9 q34 7 q27 21 rfl rfl) q79 q95 q98) _ q104 :); have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q34 _ q40 q11 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q30 _
       (Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) q93 q16 q98) _ q105 :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 7 q27 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@Iff.mp _ _
       (@Iff.refl _) (@printed_good p G qi1 k C V c pos b g v w ok a)) (Tropic.Step.cmp_link _ _ _ _ q79 q95) _ (Tropic.Mag.plus _ _ _ _ q100 _ q106) (@Tropic.checked q9 q34 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q107 q108) :) :); have q111 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) q110 :); have q129 := (fun (q80 : ¬Tropic.Promo q9 false q29 q31) =>
       have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q34 18 q31 21 rfl rfl) q80 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q111 (Tropic.Pack.spot
       (Nat.pow 21 18)) q112 :); (Tropic.Lin.finish q9 q34 true q29 true (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.spot
       (Nat.pow 21 18)))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q113) 0 (@Tropic.checked q9 q34 _ 21 rfl rfl) q127 :) :); have q130 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q129) :); have q133 := (Tropic.Mag.strong _ _
       (Scale.v G) _ _ _ (Tropic.spot_intro q9 q34 7 q27 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@printed_good p G qi1 k C V c pos b g v w ok a)) (Tropic.Step.cmp_link _ _ _ _ q79 q95) :);
       have q134 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q34 _ _ (@Tropic.Mag.ofMul q9 q34 q29 _ (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q26 _ (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) q30 _
       (Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q40 q11 q30 q93 q16))) _ q133 :); have q135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q134) _ (@Tropic.Mag.plus q9 q34 _ _
       (@Tropic.Mag.weak q9 q34 _ q40 q11 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q30 _ (Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) q93 q16 (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.plus q9 q34 _ _
       (@Tropic.Mag.weak q9 q34 _ q40 q26 _ (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) q27 _ (Tropic.spot_intro q9 q34 7 q27 21 rfl rfl) q79 q95 (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q34 _ q40 q29 _
       (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q31 _ (Tropic.spot_intro q9 q34 18 q31 21 rfl rfl) q130 q103 (Tropic.Mag.twoMark q9 (Scale.v G))))) :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q34 18 q31 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q62 (Tropic.Step.cmp_link _ q40 _ _ q130 q103) _ q135 (@Tropic.checked q9 q34 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q136 :) :);
       have q138 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q34 7 q27 21 rfl rfl) q137 :); have q177 := (Tropic.Mag.plus _ _ _ _ q132 _ (@Tropic.Mag.ofUnit q9 q34 _ _ (@Tropic.Mag.ofMul q9 q34 q29 _
       (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q26 _ (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) q30 _ (Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q40 q11 q30 q93 q16))) :); have q180 := (fun
       (q139 : Tropic.Cmp q9 q40 q26 q28) => have q178 := (Tropic.Mag.plus _ _ _ _ q177 _ (@Tropic.Mag.plus q9 q34 _ _ (@Tropic.Mag.weak q9 q34 _ _ q29 _ (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q11 _
       (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@Scale.R.mod G _) q103 (@Tropic.Mag.rootMark q9 _)) _ (@Tropic.Mag.plus q9 q34 _ _ (@Tropic.Mag.weak q9 q34 _ q40 q11 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q30 _
       (Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) q93 q16 (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q34 _ q40 q26 _ (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) q28 _ (Tropic.spot_intro q9 q34 9 q28 21 rfl rfl) q139 q95
       (Tropic.Mag.twoMark q9 (Scale.v G))))) :); have q179 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 9 q28 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q176 (Tropic.Step.cmp_link _ _ _ _ q139 q95) _ q178
       (@Tropic.checked q9 q34 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q179 :) :); have q181 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q34 9 q28 21 rfl rfl) q180 :); have q182 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 21 7)) q138 (Tropic.Pack.spot (Nat.pow 21 9)) q181 :); have q184 := (fun (q74 : ¬Tropic.Cmp q9 q40 q26 (Tropic.Op.sub q9 q26 q24)) => have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (@Tropic.spot_intro q9 q34 10 _ 21 rfl rfl) q74 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ q76 (Tropic.Pack.spot (Nat.pow 21 10)) q77 :); (Tropic.Lin.finish q9 q34 false q26 false (Tropic.Pack.spot (Nat.pow 21 6))
       (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))) (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
       (Tropic.Pack.spot (Nat.pow 21 9)))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q182) 0 (@Tropic.checked q9 q34 _ 21 rfl rfl) q95 :) :); have q185 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q184) q95 :);
       have q186 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 q26 q25) true (Tropic.Op.maxComp q9 q24 q25 q185) :); have q187 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro q9 q34 5 _ 21 rfl rfl) q186 :); have q193 := (fun
       (q189 : Tropic.Promo q9 false q26 q28) => have q190 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q189) q95 :); have q191 := (Tropic.Mag.plus _ _ _ _ q177 _ (@Tropic.Mag.plus q9 q34 _ _
       (@Tropic.Mag.weak q9 q34 _ _ q29 _ (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q11 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@Scale.R.mod G _) q103 (@Tropic.Mag.rootMark q9 _)) _ (@Tropic.Mag.plus q9 q34 _ _
       (@Tropic.Mag.weak q9 q34 _ q40 q11 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q30 _ (Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) q93 q16 (Tropic.Mag.twoMark q9 (Scale.v G))) _ (@Tropic.Mag.weak q9 q34 _ q40 q26 _
       (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) q28 _ (Tropic.spot_intro q9 q34 9 q28 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q189) q95 (Tropic.Mag.twoMark q9 (Scale.v G))))) :); have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q34 9 q28 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q176 q190 _ q191 (@Tropic.checked q9 q34 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q192 :) :);
       have q194 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q34 9 q28 21 rfl rfl) q193 :); have q203 := (fun (q197 : Tropic.Good q9 true true q26) => have q201 := (Tropic.Step.prod_sign q9 q29 q26 q30 rfl false true
       (Classical.byContradiction q200) q197 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q92) q201 :) :); have q205 := (fun (q66 : ¬Tropic.Promo q9 false q26 q27) => have q188 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q9 q34 7 q27 21 rfl rfl) q66 :); have q195 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 7)) q188 (Tropic.Pack.spot (Nat.pow 21 9)) q194 :); have q196 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 5))) q187 _ q195 :); (Tropic.Lin.finish q9 q34 true q26 true (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot
       (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 9)))))
       (Tropic.Lin.plus _ _ _ _ _ q73 _ q196) 0 (@Tropic.checked q9 q34 _ 21 rfl rfl) q203 :) :); have q206 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q205) :); have q210 := (fun (q65 : Tropic.Cmp q9 q40 q29 q10) =>
       have q207 := (Tropic.Mag.plus _ _ _ _ q100 _ (@Tropic.Mag.plus q9 q34 _ _ (@Tropic.Mag.weak q9 q34 _ q40 q11 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q30 _ (Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) q93 q16 q98) _
       (@Tropic.Mag.plus q9 q34 _ _ (@Tropic.Mag.weak q9 q34 _ q40 q26 _ (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) q27 _ (Tropic.spot_intro q9 q34 7 q27 21 rfl rfl) q206 q95 q98) _ (@Tropic.Mag.weak q9 q34 _ q40 q29 _
       (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q10 _ (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) q65 q103 q98))) :); have q208 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q34 7 q27 21 rfl rfl) _ _
       (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@printed_good p G qi1 k C V c pos b g v w ok a)) (Tropic.Step.cmp_link _ q40 _ _ q206 q95) _ q207 (@Tropic.checked q9 q34 _ 21 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q208 q108) :) :); have q211 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q34 16 q10 21 rfl rfl) q210 :); have q215 := (fun
       (q63 : ¬Tropic.Promo q9 false q29 q31) => have q212 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q34 18 q31 21 rfl rfl) q63 :); have q213 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 16))) q211 (Tropic.Pack.spot (Nat.pow 21 18)) q212 :); (Tropic.Lin.finish q9 q34 true q29 true (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 21 16))) (Tropic.Pack.spot (Nat.pow 21 18)))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q213) 0 (@Tropic.checked q9 q34 _ 21 rfl rfl) q127 :) :); have q216 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q215) :);
       have q217 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q9 q34 7 q27 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@printed_good p G qi1 k C V c pos b g v w ok a))
       (Tropic.Step.cmp_link _ q40 _ _ q206 q95) :); have q218 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q34 _ _ (@Tropic.Mag.ofMul q9 q34 q29 _ (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q26 _
       (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) q30 _ (Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q40 q11 q30 q93 q16))) _ q217 :); have q219 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q132 _ q218) _ (@Tropic.Mag.plus q9 q34 _ _ (@Tropic.Mag.weak q9 q34 _ q40 q11 _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q30 _ (Tropic.spot_intro q9 q34 13 q30 21 rfl rfl) q93 q16 (Tropic.Mag.twoMark q9
       (Scale.v G))) _ (@Tropic.Mag.plus q9 q34 _ _ (@Tropic.Mag.weak q9 q34 _ q40 q26 _ (Tropic.spot_intro q9 q34 6 q26 21 rfl rfl) q27 _ (Tropic.spot_intro q9 q34 7 q27 21 rfl rfl) q206 q95 (Tropic.Mag.twoMark q9 (Scale.v G))) _
       (@Tropic.Mag.weak q9 q34 _ q40 q29 _ (Tropic.spot_intro q9 q34 14 q29 21 rfl rfl) q31 _ (Tropic.spot_intro q9 q34 18 q31 21 rfl rfl) q216 q103 (Tropic.Mag.twoMark q9 (Scale.v G))))) :); have q221 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q34 18 q31 21 rfl rfl) _ _ (Tropic.spot_intro q9 q34 12 q11 21 rfl rfl) q62 (Tropic.Step.cmp_link _ q40 _ _ q216 q103) _ q219 q220 :); (Tropic.Mag.finish _ _ q221 :)
     exact Classical.byContradiction q222)
  (set_option backward.isDefEq.respectTransparency false in
   have q4 := fun (q1 : ¬Scale.res G price * 0 - dim V ≤ 0) => have q2 : (0 : (Scale.R G)) < (Scale.res G price * 0 - dim V) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination pos + q2 : (0 : (Scale.R G)) < 0) :)
   exact Classical.byContradiction q4)

/-- Meet penalty with permitted emits. -/
theorem printed_lift (p : Concert) (P : Recipient C) (o : Output P) :
    ∃ (W : C.Obj) (ok : W.Sub → Prop) (u : Note p → W.Sub),
      P W ok ∧ Legal u ∧ (∀ j, ok (emit u j)) ∧ fine (decode u) ≤ 0 := by
  obtain ⟨W,ok,c,input,pos,issue⟩ :=
    o p.I (by (set_option backward.isDefEq.respectTransparency false in
               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
               let q5 := Q 502900000
               have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
               let q8 := Tropic.Step.one q4
               have q9 := Tropic.Step.cmp_link q4 (Scale.v precision) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
               let q11 := Tropic.Step.cost q4 (Scale.v precision)
               have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               have q13 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hnatCast
                 (hcard p.I)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 1 q8 11 rfl rfl
               have q14 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q13)
               have q15 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Scale.v accuracy) q5) _ q14
               let q17 := Tropic.Step.two q4
               have q20 := fun (q18 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q18)
               have q27 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hnatCast
                 (hcard p.I)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 0 q11 11 rfl rfl
               have q28 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hnatCast
                 (hcard p.I)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 2 (Scale.v precision) 11 rfl rfl
               have q29 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v accuracy) q5)
               have q32 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q8 _ q13 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _
                 (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
               have q33 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hnatCast
                 (hcard p.I)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 6 (Tropic.Op.sub q4 2 (Scale.v precision)) 11 rfl rfl
               have q34 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v precision))) (Tropic.Op.leSub q4 2 (Scale.v precision)) (Scale.two_le (QS 502900000))
               have q37 := fun (q31 : ¬Tropic.Promo q4 true q8 (Scale.v precision)) => have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q28 q31) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q33 q34) :);
                 (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hnatCast (hcard p.I))
                    fun h => Q 503000000) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot
                    (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))))
                    (Tropic.Lin.plus _ _ _ _ _ q32 _ q35) 1 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
               have q38 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37)
               have q39 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v accuracy) q5)
               have q40 := Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ q13 (And.left (QS_cmp 502900000)) (Tropic.Step.cmp_link _ q17 _ _ q38 q9) (Tropic.Mag.rightMark _ _ _ _ q39)
               have q43 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hnatCast
                 (hcard p.I)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 3 (hnatCast (hcard p.I)) 11 rfl rfl
               have q45 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hnatCast
                 (hcard p.I)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
               have q47 := @Nat.le_of_ble_eq_true (Nat.succ 502900000) 503000000 rfl
               have q48 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 503000000) q8) (@Iff.refl _) (Q_gap q47)
               have q49 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q13 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q48) (@Tropic.Mag.leftMark q4 _ _ q5 q39)
               have q50 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hnatCast
                 (hcard p.I)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 4 (Q 503000000) 11 rfl rfl
               have q51 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hnatCast
                 (hcard p.I)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
               have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q50 q48 q9 _ q49 q51
               have q54 := fun (q1 : ¬Scale.Mod accuracy (hnatCast (hcard p.I))) => have q10 := (Tropic.Step.cmp_z q4 (Scale.v accuracy) (hnatCast (hcard p.I)) q8 q1 :); have q26 := (fun (q16 : Tropic.Cmp q4 q17 q11 q8) =>
                 have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q11 11 rfl rfl) _ _ q13 q16 q20 (Tropic.Mag.twoMark q4 (Scale.v accuracy)) :); have q22 := (Tropic.Mag.plus _ _ _ _
                 (@Tropic.Mag.ofUnit q4 _ _ _ q14) _ q21 :); have q23 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q11 11 rfl rfl) _ q22 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _
                 (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q13 (Concert.size p) q10 q23 :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q1 q9 _ q24 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                 (Tropic.Mag.finish _ _ q25 :) :); have q30 := (Tropic.Mag.weak _ _ _ q17 _ _ q27 _ _ q28 (Tropic.Step.cost_ub _ _ q26) q20 q29 :); have q41 := (Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q30 _ q40) :);
                 have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q41 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q13 (Concert.size p) q10 q42 :);
                 have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q43 q1 q9 _ q44 q45 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q52) :)
               exact Classical.byContradiction q54)) p.menu (by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                 let q5 := Q 502900000
                                                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                   (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                                                                 let q8 := Tropic.Step.one q4
                                                                 have q9 := Tropic.Step.cmp_link q4 (Scale.v precision) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
                                                                 let q10 := Tropic.Step.cost q4 (Scale.v precision)
                                                                 have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                 have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision))
                                                                                                       (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hlog (hnatCast (HFinset.card p.menu) + 1)) fun h => Q 503000000) (Tropic.fork q4 5
                                                                   (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 1 q8 11 rfl rfl
                                                                 have q13 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q12)
                                                                 have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Scale.v accuracy) q5) _ q13
                                                                 let q16 := Tropic.Step.two q4
                                                                 have q19 := fun (q17 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q17)
                                                                 have q26 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision))
                                                                                                       (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hlog (hnatCast (HFinset.card p.menu) + 1)) fun h => Q 503000000) (Tropic.fork q4 5
                                                                   (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 0 q10 11 rfl rfl
                                                                 have q27 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision))
                                                                                                       (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hlog (hnatCast (HFinset.card p.menu) + 1)) fun h => Q 503000000) (Tropic.fork q4 5
                                                                   (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 2 (Scale.v precision) 11 rfl rfl
                                                                 have q28 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v accuracy) q5)
                                                                 have q31 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q8 _ q12 1 2
                                                                   (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) _ _ q27 _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl)
                                                                   (@Tropic.Op.subRow q4 _ _)))
                                                                 have q32 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision))
                                                                                                       (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hlog (hnatCast (HFinset.card p.menu) + 1)) fun h => Q 503000000) (Tropic.fork q4 5
                                                                   (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 6 (Tropic.Op.sub q4 2 (Scale.v precision)) 11 rfl rfl
                                                                 have q33 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v precision))) (Tropic.Op.leSub q4 2 (Scale.v precision)) (Scale.two_le (QS 502900000))
                                                                 have q36 := fun (q30 : ¬Tropic.Promo q4 true q8 (Scale.v precision)) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                   (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q27 q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q32 q33) :);
                                                                   (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision)) (Tropic.fork q4 4
                                                                      (Tropic.fork q4 3 (fun h => hlog (hnatCast (HFinset.card p.menu) + 1)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2
                                                                      (Scale.v precision))) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                      (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                                                                      (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q34) 1 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                                 have q37 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36)
                                                                 have q38 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v accuracy) q5)
                                                                 have q39 := Tropic.Mag.weak _ _ _ _ _ _ q27 _ _ q12 (And.left (QS_cmp 502900000)) (Tropic.Step.cmp_link _ q16 _ _ q37 q9) (Tropic.Mag.rightMark _ _ _ _ q38)
                                                                 have q42 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision))
                                                                                                       (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hlog (hnatCast (HFinset.card p.menu) + 1)) fun h => Q 503000000) (Tropic.fork q4 5
                                                                   (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 3 (hlog (hnatCast (HFinset.card p.menu) + 1)) 11 rfl rfl
                                                                 have q45 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision))
                                                                                                    (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hlog (hnatCast (HFinset.card p.menu) + 1)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h =>
                                                                   2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                                                 have q47 := @Nat.le_of_ble_eq_true (Nat.succ 502900000) 503000000 rfl
                                                                 have q48 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 503000000) q8) (@Iff.refl _) (Q_gap q47)
                                                                 have q49 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q48)
                                                                   (@Tropic.Mag.leftMark q4 _ _ q5 q38)
                                                                 have q50 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision))
                                                                                                       (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hlog (hnatCast (HFinset.card p.menu) + 1)) fun h => Q 503000000) (Tropic.fork q4 5
                                                                   (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) 4 (Q 503000000) 11 rfl rfl
                                                                 have q51 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q10) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v precision))
                                                                                                    (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hlog (hnatCast (HFinset.card p.menu) + 1)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h =>
                                                                   2) fun h => Tropic.Op.sub q4 2 (Scale.v precision))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
                                                                 have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q50 q48 q9 _ q49 q51
                                                                 have q54 := fun (q1 : ¬Scale.Mod accuracy (hlog (hnatCast (HFinset.card p.menu) + 1))) => have q25 := (fun (q15 : Tropic.Cmp q4 q16 q10 q8) =>
                                                                   have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q10 11 rfl rfl) _ _ q12 q15 q19 (Tropic.Mag.twoMark q4 (Scale.v accuracy)) :);
                                                                   have q21 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ q13) _ q20 :); have q22 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q10 11 rfl rfl) _ q21
                                                                   (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) _ _ q12 (Concert.bound p)
                                                                   (@Tropic.Step.cmp_z q4 _ _ q8 q1) q22 :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q4 _ 3 _ 11 rfl rfl) q1 q9 _ q23
                                                                   (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q24 :) :); have q29 := (Tropic.Mag.weak _ _ _ q16 _ _ q26 _ _ q27 (Tropic.Step.cost_ub _ _ q25) q19 q28 :);
                                                                   have q40 := (Tropic.Mag.plus _ _ _ _ q14 _ (Tropic.Mag.plus _ _ _ _ q29 _ q39) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q40
                                                                   (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q43 := (Tropic.Step.cmp_z q4 (Scale.v accuracy) (hlog (hnatCast (HFinset.card p.menu) + 1)) q8 q1 :);
                                                                   have q44 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ q12 (Concert.bound p) q43 q41 :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q42 q1 q9 _ q44 q45 :);
                                                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q52) :)
                                                                 exact Classical.byContradiction q54))
  refine ⟨W,ok,encode (printed c),input,by exact fun I => Plot.app (Plot.app (legal_encode I) (legal_auto W I)) (legal_printed c I),fun j => ?_,?_⟩
  · rw [emit,printed_id,encode,printed,exactSheet]
    have lim (v l) : (c.flag v l).Within (grid G).lo (grid G).hi := by
      rw [mesh.lo,mesh.hi]; exact c.box ..
    rw [(lim _ _).cut_round]
    exact issue ..
  · rw [printed_id]
    exact fine_le (by exact fun I => legal_printed c I) (fun _ => printed_charge c pos ..)
