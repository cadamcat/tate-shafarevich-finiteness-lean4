-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Pass
public import OAI.NumberTheory.EllipticRank.XTR.BaseSpec

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}}

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

namespace Port
variable {b} (w : b.Port) {A B : Wire}
attribute [local instance] wire_small

abbrev cell : Wire := ⟨fixed Unit⟩
/-- Room of a single cell; compiled object of dimension one. -/
abbrev stone := w.room cell

theorem dim_stone : w.stone.dim = 1 := by
  rw [stone,w.room_dim]
  rw [show (hcard cell.ix : ℝˢ) = 1 by change (hcard (fixed Unit) : ℝˢ) = 1; (suffices q0 : @Eq ℝ (Nat.cast (Nat.card Unit)) 1 from (by
                                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                                 have q1 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (fixed Unit))
                                                                                 have q2 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                                                 have q3 := @Transfer.tr_std ShelfModel.Stage.first Type Unit
                                                                                 have q4 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Unit) _ (fun i => Unit) q2 q3
                                                                                 have q5 := Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (fixed Unit)) _ q4
                                                                                 have q6 := Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (fixed Unit)) _ (fun i => Nat.card Unit) q2 q5
                                                                                 have q7 := Transfer.tr_eq _ _ (hnatCast (hcard (fixed Unit))) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q1 _ q6) (@Transfer.tr_std ShelfModel.Stage.first ℝ 1)
                                                                                 exact Transfer.finish _ _ q7 (fun (q8 : ShelfModel.Sample) => q0))); simp]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.res compileScale 1
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.R.val q2
   let q6 := Tropic.Step.one q4
   let q8 := 1 - q5
   have q9 := XRTrop.up compileScale q6 (Tropic.X.G.one q4 XRTrop.arch)
   have q10 := Tropic.X.G.sub _ _ _ _ q8 q9 (XRTrop.val compileScale q2) (Tropic.Op.subRow q4 q6 q5)
   have q11 := Tropic.Op.impApp _ _ (@Scale.res_approx compileScale 1) (@Scale.R.mod compileScale 1)
   have q12 := Iff.refl (¬Grow (Scale.v compileScale) 1 q8)
   have q15 := fun (q7 : ¬Tropic.Good q4 false false q8) => have q13 := (Tropic.X.G.lower _ _ _ q10 rfl q7 :); (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v compileScale) q6 q8) q12 q11 q13 :)
   have q16 := Tropic.Step.of_zero q4 q8 true (Classical.byContradiction q15)
   let q17 := Tropic.Op.sub q4 q5 q6
   let q18 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q19 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
   have q20 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q21 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q20 q19
   have q22 := Tropic.X.NF.sub _ q6 _ q8 _ _ _ (Tropic.Op.subRow q4 q6 q5) (Tropic.X.NF.one q4) (Tropic.X.NF.atom q4 q5) q21
   have q23 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
   have q25 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q23 q20 q24
   have q26 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q17 _ _ q18 q22 q16) q25
   have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q28 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q29 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q27 q28
   have q30 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q6) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.one q4) q29
   have q31 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q26 q30) (@Tropic.X.D.doneNeg q4 _ q17 q18 _ (@Tropic.X.D.good q4 _ q17 _ q8 q18 q22 (@Tropic.Step.of_zero q4 q8 _ (Classical.byContradiction q15))) q30 q25)
   have q32 := @Iff.mpr (@Eq (NSA.Obj.El (fixed ℝ)) q5 (@Scale.R.val compileScale 1)) (Tropic.Good q4 false false q17) (Tropic.Op.eqSub q4 q5 q6) q31
   have q33 := fun (q1 : ¬q2 = 1) => q1 (Iff.mpr (@RTrop.eq compileScale q2 1) q32)
   exact Classical.byContradiction q33)

abbrev coil (I : NSA.Obj.{0}) : Wire := Little.pi (fun _ : I => cell)

theorem coil_count [compileScale.Small I] : hcard (coil I).ix = hcard I := by
  rw [coil,Little.pi_ix _ (by exact fun I_1 => plot_fun fun J r x a => legal_auto cell J)]
  let P := Little.pack (fun _ : I => cell)
  change hcard (ISigma P) = _
  have hi := (inferInstance : compileScale.Small I).finite
  have e : ∀ i, P i = fixed Unit := Little.pack_apply _ (by exact fun I_1 => plot_fun fun J r x a => legal_auto cell J)
  generalize P = q at *
  (suffices qqq0 : ∀ {I : Type}, Finite I → ∀ (q : I → Type), (∀ (i : I), q i = Unit) → Nat.card (Sigma q) = Nat.card I from (by
      set_option backward.isDefEq.respectTransparency false in
      have qq46 := fun (qq1 : ShelfModel.Stage) => have qq44 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 I qq2) => have qq4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp qq1 _ _ _ _
        (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ I _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) :); have qq43 := (fun (qq5 : Reidx qq1) (qq6 : ∀ (i : ShelfModel.Sample), Finite (qq2 (qq5.run i))) =>
        have qq7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq5.run i)) (@Transfer.Prog.models_empty qq5.stage) (Rep.reidx qq3 qq5) :); have qq8 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 1) (GermKit.U.standard (Type 1)) _ (fixed Type) _ (fun i => Type) qq7 (@Transfer.tr_std qq5.stage (Type 1) Type) :); have qq9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq8 :); have qq41 := (fun
        (qq10 : Reidx qq5.stage) (qq11 : (i : ShelfModel.Sample) → qq2 (qq5.run (qq10.run i)) → Type) (qq12 : Rep qq10.stage q qq11) => have qq24 := (fun (qq13 : NSA.Obj.El I) (qq14 : Reidx qq10.stage) (qq15 : (i : ShelfModel.Sample) → qq2
        (qq5.run (qq10.run (qq14.run i)))) (qq16 : Rep qq14.stage qq13 qq15) => have qq17 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq5) qq10) qq14 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
        (fun i => qq2 (qq5.run (qq10.run (qq14.run i)))) (@Transfer.Prog.models_empty qq14.stage) qq17 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (fixed Type) _ (fun i => Type) qq18
        (@Transfer.tr_std qq14.stage (Type 1) Type) :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Type)) _ q _ (fun i => qq11 (qq14.run i)) qq19 (Rep.reidx qq12 qq14) :);
        have qq21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ qq13 _ qq15 qq20 qq16 :); have qq22 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I (fixed Type) q qq13) _ qq21 :); (Transfer.tr_eq _ _
        (ieval q qq13) _ _ _ qq22 (@Transfer.tr_std qq14.stage Type Unit) :) :); have qq25 := (Transfer.tr_all _ _ (fun i => ieval q i = fixed Unit) (fun i i_1 => qq11 i i_1 = Unit) (Rep.reidx (Rep.reidx qq3 qq5) qq10) qq24 :);
        have qq40 := (fun (qq26 : Reidx qq10.stage) (qq27 : ∀ (i : ShelfModel.Sample) (i_1 : qq2 (qq5.run (qq10.run (qq26.run i)))), qq11 (qq26.run i) i_1 = Unit) => have qq28 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq5) qq10) qq26 :);
        have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => qq2 (qq5.run (qq10.run (qq26.run i)))) (@Transfer.Prog.models_empty qq26.stage) qq28 :); have qq30 := (Transfer.Prog.models_push _
        (fun ρ => ρ.2 → Type) (Arr I (fixed Type)) _ q _ (fun i => qq11 (qq26.run i)) qq29 (Rep.reidx qq12 qq26) :); have qq31 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ qq30 :); have qq32 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (ISigma q) _ (fun i => Sigma (qq11 (qq26.run i))) (@Transfer.Prog.models_empty qq26.stage) qq31 :); have qq33 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (ISigma q)) _ qq32 :);
        have qq34 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ qq29 :); have qq35 := (Transfer.tr_eq _ _ (hcard (ISigma q)) (hcard I) _ _ qq33 qq34 :); have qq38 := (fun (qq36 : ShelfModel.Sample) => qqq0 (qq6 (qq10.run
        (qq26.run qq36))) _ (qq27 qq36) :); (Transfer.doneBase qq26.stage _ (Transfer.finish _ _ qq35 qq38) :) :); (Transfer.dischargeProof _ _ _ e _ qq25 qq40 :) :); (Transfer.discharge _ _ (Arr I (fixed Type)) _ _ qq9 qq41 :) :);
        (Transfer.dischargeProof _ _ _ hi _ qq4 qq43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq44 :)
      exact Transfer.doneClose _ _ qq46); rename_i qqc0; clear I coil_count qqc0 P hi q e; intro I hi q e)
  rw [show q = (fun _ => Unit) from funext e]
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card,Fintype.card_sigma]

private theorem whole_ext (A : Wire) (n d : w.K.Zone A) (l : d ≤ n)
    (e : (⟨A,n,d,l⟩ : w.K.Obj).dim = (w.room A).dim) :
    (⟨A,n,d,l⟩ : w.K.Obj) = w.room A := by
  rw [Lucid.dim (w.room A)] at e
  change n.dim - d.dim = _ at e
  have h := Whole.le (w.room A) n
  have eqn := Zone.eq_of_le_of_dim_ge h (e ▸ sub_le_self _ d.dim_nonneg)
  subst n
  have eqd : d = ⊥ := Zone.dim_eq_zero.mp (sub_eq_self.mp e)
  subst d
  rfl

/-- Power of stone equals corresponding room by dimension. -/
theorem room_coil [compileScale.Small I] : w.stone.pow I = w.room (coil I) := by
  have e : (w.stone.pow I).dim = (w.room (coil I)).dim := by
    rw [dim_pi (hA := by exact fun I_1 => plot_fun fun J r x a => legal_auto (stone w) J) (fun _ : I => w.stone),Scale.sum_const,w.dim_stone,mul_one,
      w.room_dim,coil_count]
  exact w.whole_ext (coil I) (w.stone.pow I).num (w.stone.pow I).den (w.stone.pow I).le e

theorem coarse : XTR.ledgerD ≤ compileScale := by (set_option backward.isDefEq.respectTransparency false in
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   let q5 := Q 510000000
                                                   have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.of_zero q4 q5 true q2)
                                                   let q8 := Tropic.Step.one q4
                                                   have q9 := Tropic.Step.cmp_link q4 (Scale.v XTR.ledgerD) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
                                                   let q12 := Tropic.Step.two q4
                                                   have q13 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                         Tropic.Step.cost q4 (Ej 0)) fun h => Ej 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => Scale.v XTR.ledgerD) (Tropic.fork q4 6 (fun h =>
                                                     Ej 5) fun h => Tropic.Op.sub q4 (Ej 0) q5)) }) 4 q8 9 rfl rfl
                                                   have q14 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q13)
                                                   have q15 := Tropic.Mag.ofUnit _ _ (Scale.v compileScale) _ q14
                                                   have q18 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                         Tropic.Step.cost q4 (Ej 0)) fun h => Ej 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => Scale.v XTR.ledgerD) (Tropic.fork q4 6 (fun h =>
                                                     Ej 5) fun h => Tropic.Op.sub q4 (Ej 0) q5)) }) 5 (Scale.v XTR.ledgerD) 9 rfl rfl
                                                   have q20 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                      Tropic.Step.cost q4 (Ej 0)) fun h => Ej 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => Scale.v XTR.ledgerD) (Tropic.fork q4 6 (fun h =>
                                                     Ej 5) fun h => Tropic.Op.sub q4 (Ej 0) q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
                                                   have q23 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                         Tropic.Step.cost q4 (Ej 0)) fun h => Ej 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => Scale.v XTR.ledgerD) (Tropic.fork q4 6 (fun h =>
                                                     Ej 5) fun h => Tropic.Op.sub q4 (Ej 0) q5)) }) 0 (Tropic.Step.cost q4 q5) 9 rfl rfl
                                                   have q24 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                         Tropic.Step.cost q4 (Ej 0)) fun h => Ej 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => Scale.v XTR.ledgerD) (Tropic.fork q4 6 (fun h =>
                                                     Ej 5) fun h => Tropic.Op.sub q4 (Ej 0) q5)) }) 1 q5 9 rfl rfl
                                                   have q25 := Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.cost_lb q4 q5) q7
                                                   have q26 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v compileScale) (Ej 0))
                                                   have q30 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 7 _ 9 rfl rfl) q5 _ q24 _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl)
                                                     (@Tropic.Op.subRow q4 _ q5)))
                                                   have q31 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q5)) (Tropic.Op.eqSub q4 (Ej 0) q5) (And.left (And.right (Ej_trigger 0)))
                                                   have q32 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                         Tropic.Step.cost q4 (Ej 0)) fun h => Ej 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => Scale.v XTR.ledgerD) (Tropic.fork q4 6 (fun h =>
                                                     Ej 5) fun h => Tropic.Op.sub q4 (Ej 0) q5)) }) 7 (Tropic.Op.sub q4 (Ej 0) q5) 9 rfl rfl
                                                   have q33 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q32 (Tropic.Step.of_zero _ _ false q31)
                                                   have q34 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                         Tropic.Step.cost q4 (Ej 0)) fun h => Ej 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => Scale.v XTR.ledgerD) (Tropic.fork q4 6 (fun h =>
                                                     Ej 5) fun h => Tropic.Op.sub q4 (Ej 0) q5)) }) 3 (Ej 0) 9 rfl rfl
                                                   have q37 := fun (q29 : ¬Tropic.Promo q4 true q5 (Ej 0)) => have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q29) (Tropic.Pack.spot (Nat.pow 9 7)) q33 :);
                                                     (Tropic.Lin.finish q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                Tropic.Step.cost q4 (Ej 0)) fun h => Ej 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => Scale.v XTR.ledgerD) (Tropic.fork q4 6 (fun h => Ej 5)
                                                        fun h => Tropic.Op.sub q4 (Ej 0) q5)) }) true q5 true (Tropic.Pack.spot (Nat.pow 9 1)) q24 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 9 7)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))
                                                        (Tropic.Pack.spot (Nat.pow 9 7)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q35) 0 (@Tropic.checked q4 _ _ 9 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                     (@Q_large _))) :)
                                                   have q38 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37)
                                                   have q39 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                         Tropic.Step.cost q4 (Ej 0)) fun h => Ej 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => Scale.v XTR.ledgerD) (Tropic.fork q4 6 (fun h =>
                                                     Ej 5) fun h => Tropic.Op.sub q4 (Ej 0) q5)) }) 2 (Tropic.Step.cost q4 (Ej 0)) 9 rfl rfl
                                                   have q40 := Tropic.Mag.weak _ _ _ q12 _ _ q34 _ _ q39 (Tropic.Step.cost_lb q4 (Ej 0)) (Tropic.Step.cmp_link _ q12 _ _ q38 q7) q26
                                                   have q41 := Tropic.Mag.plus _ _ _ _ q40 _ (@Tropic.Mag.weak q4 _ _ q12 q5 _ q24 _ _ q34 q38 q7 q26)
                                                   have q45 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                                   have q46 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 5) q8) (@Iff.refl _) q45
                                                   have q47 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                         Tropic.Step.cost q4 (Ej 0)) fun h => Ej 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => Scale.v XTR.ledgerD) (Tropic.fork q4 6 (fun h =>
                                                     Ej 5) fun h => Tropic.Op.sub q4 (Ej 0) q5)) }) 6 (Ej 5) 9 rfl rfl
                                                   have q48 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v compileScale) (Ej 0))
                                                   have q49 := Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ q13 (And.right (EjS_cmp 5)) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.leftMark _ _ _ _ q48)
                                                   have q50 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.cost q4 q5) fun h => q5) (Tropic.fork q4 2 (fun h =>
                                                                                      Tropic.Step.cost q4 (Ej 0)) fun h => Ej 0)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q8) fun h => Scale.v XTR.ledgerD) (Tropic.fork q4 6 (fun h =>
                                                     Ej 5) fun h => Tropic.Op.sub q4 (Ej 0) q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))))) 9 rfl rfl
                                                   have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q47 q46 q9 _ q49 q50
                                                   have q53 := fun (q1 : ¬XTR.ledgerD ≤ compileScale) => have q10 := (Tropic.Step.cmp_z q4 (Scale.v compileScale) (Scale.v XTR.ledgerD) q8 q1 :); have q22 := (fun (q11 : Tropic.Cmp q4 q12
                                                     (Tropic.Step.cost q4 q5) q8) => have q16 := (Tropic.Mag.plus _ _ _ _ q15 _ (@Tropic.Mag.weak q4 _ _ q12 _ _ (@Tropic.spot_intro q4 _ 0 _ 9 rfl rfl) q8 _ q13 q11
                                                     (@Tropic.Step.cmp_link q4 q12 q5 _ (@Tropic.Step.cost_lb q4 q5) q7) (@Tropic.Mag.twoMark q4 _)) :); have q17 := (Tropic.Mag.forceMark _ _ _ _ _
                                                     (@Tropic.spot_intro q4 _ 0 _ 9 rfl rfl) _ q16 (@Tropic.checked q4 _ _ 9 rfl rfl) :); have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q13 (And.left (QS_cmp 510000000)) q10 q17 :);
                                                     have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q18 q1 q9 _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :) :); have q27 := (Tropic.Mag.weak _ _ _ q12 _ _ q23 _ _ q24
                                                     (Tropic.Step.cost_ub _ _ q22) q25 q26 :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 9 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _
                                                     (@Tropic.Mag.rootMark q4 _))) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q28 _ q41)
                                                     (@Tropic.checked q4 _ _ 9 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q13 (And.left (QS_cmp 510000000)) q10 q42 :);
                                                     have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q18 q1 q9 _ q43 q20 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q51) :)
                                                   exact Classical.byContradiction q53)

variable (A)

set_option maxHeartbeats 4000000 in
/-- Vertical on a Little room. -/
def vertical [XTR.ledgerD.Small A.ix] :
    XTR.Vertical XTR.ledgerD (p.V.pow A.ix) (w.room A) where
  slack := b.slack
  legal_slack := by exact fun I => Plot.app (Plot.app (legal_slack b I) (legal_auto A.ix I)) (plot_proof fun i => wire_small A)
  sl_nn x := by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1 _
                 have q2 := @wire_small _ qi1 A
                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                 let q6 := Tropic.Step.two q5
                 let q7 := Scale.R.val (slack b x)
                 let q8 := @min (NSA.Obj.El (fixed ℝ)) _ q7 (@Scale.R.val z.G 0)
                 let q10 := Tropic.Step.zero q5
                 let q11 := Tropic.Op.sub q5 q10 q8
                 let q13 := Tropic.Step.one q5
                 have q15 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                 have q16 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 5) q13) (@Iff.refl _) q15
                 have q17 := Tropic.Step.cmp_link q5 (Scale.v compileScale) (Ej 5) q13 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16)
                 have q18 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q19 := Tropic.X.NF.sub _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ _ (Tropic.Op.subRow q5 q10 q8) (@Eq.refl (Hy ℝ) q10) (Tropic.X.NF.atom q5 q8) q18
                 have q29 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                   (Tropic.X.NF.setup q5))))
                 have q30 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q18 q29
                 have q31 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q7 q8) (Tropic.X.NF.atom q5 q7) (Tropic.X.NF.atom q5 q8) q30
                 have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q33 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                 have q34 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q32 q18 q33
                 have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q37 := Tropic.X.NF.sub q5 q10 q7 (0 - q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1)
                   (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                   (Tropic.Op.subRow q5 q10 q7) rfl (Tropic.X.NF.atom q5 q7) q36
                 have q38 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (max (0 - q7) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                   (Tropic.X.NF.setup q5))))
                 have q39 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q32 q38
                 have q40 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (max (0 - q7) 0) (0 - q7)) (Tropic.X.NF.atom q5 (max (0 - q7) 0)) q37 q39
                 have q41 := Tropic.X.D.good _ true q8 false _ _ q40 (Tropic.Op.maxX q5 (0 - q7) q10)
                 have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (max (0 - q7) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (max (0 - q7) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q45 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q44 q29
                 have q47 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                   (Tropic.X.NF.setup q5))))
                 have q48 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q36 q47
                 have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q56 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => max (0 - q7) 0) (Tropic.fork q5 1 (fun h => q13) fun h => q8) }) 0 (max (0 - q7) 0) 7 rfl rfl
                 have q57 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => max (0 - q7) 0) (Tropic.fork q5 1 (fun h => q13) fun h => q8) }) 1 q13 7 rfl rfl
                 have q58 := @nn _ qi1 m p _ q2 d b (@Little.Wire.small compileScale A) x
                 have q59 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v compileScale) q13 (max (0 - q7) 0)) (@Iff.refl _) q58
                 have q61 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => max (0 - q7) 0) (Tropic.fork q5 1 (fun h => q13) fun h => q8) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
                 have q63 := fun (q1 : ¬Scale.Tiny compileScale (Scale.R.val (min (slack b x) 0))) => have q14 := (fun (q12 : ¬Tropic.Cmp q5 (Scale.v compileScale) q13 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q12) :); have q23 := (fun
                   (q9 : ¬Tropic.Cmp q5 q6 q8 q11) => have q20 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q19 q9) q18 :); have q21 := (Tropic.X.D.donePos _ _ _ _ q20 (Tropic.X.NF.atom q5 q8) :);
                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q17 q21 :) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q14) q17 :); have q27 := (fun (q25 : ¬Tropic.Good q5 false false
                   (Tropic.Op.sub q5 q7 q8)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q24 (Tropic.Op.minComp q5 q7 q10 q25) :); have q28 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q27) :);
                   have q35 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q8 _ _ _ q31 q28) q34 :); have q54 := (fun (q3 : ¬Tropic.Cmp q5 q6 q8 (max (0 - q7) 0)) => have q42 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q5
                   (max (0 - q7) 0)) q3 :); have q46 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q42 q43) q41 q45 :); have q49 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q35 q46 q48)
                   (Tropic.X.NF.atom q5 q8) :); have q50 := (Tropic.X.D.good _ _ q11 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                   (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q8) q49 :); have q52 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.minY q5 q7 q10) (Tropic.X.D.doneNeg _ _ _ _ _ q50 q19 q51) :); (Tropic.Step.cmp_link _ _ _ _
                   (Classical.byContradiction q23) q24 q52 :) :); have q55 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q24 :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ _ _ q13 _ q57 q8 _
                   (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) (Classical.byContradiction q14) q17 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q6 q8 _ (@Tropic.spot_intro q5 _ 2 q8 7 rfl rfl) _ _ q56
                   (Classical.byContradiction q54) q24 (@Tropic.Mag.twoMark q5 _)) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ q56 _ _ q57 q59 q55 _ q60 q61 :); (Tropic.Mag.finish _ _ q62 :)
                 exact Classical.byContradiction q63)
  sl_inf_sup := b.submod
  south := b.s.pow A.ix
  north := b.n.pow A.ix
  ord := Sector.pow_mono b.le
  sl_south := b.tight_s.2.2
  sl_north := b.tight_n.2.2
  coarse := coarse
  fine := high z
  pass := w.post A
  pass_legal {_ _ x} l t := by
    let k x (_ : b.Tight x) := w.post A x
    have lk : Legal k := w.legal_post A
    change Legal (fun i => k _ (t i))
    exact fun I =>
            plot_fun fun J r x_1 a =>
              Plot.app (Plot.app (lk J) (Plot.app (l J) ‹Plot x_1›)) (plot_proof fun i => t (x_1 i))
  pass_inf t u := Sub.zone_injective (w.read_inf A t u)
  pass_sup t u := Sub.zone_injective (w.read_sup A t u)
  onto {_ _ y} l := by
    obtain ⟨x,lx,tx,e⟩ := w.read_onto A (U := fun i => (y i).zone) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_zone J) (legal_auto (room w A) J)) (Plot.app (l J) ‹Plot x›))
    exact ⟨x,lx,tx,fun i => Sub.zone_injective (e i)⟩
  unit := b.unit
  unit_pos := b.unit_pos
  bound := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := Input.instLightGMarks z
     have q3 := @wire_small _ qi1 A
     let q4 := Sub.leak (Sector.pow b.n A.ix).lo (Sector.pow b.s A.ix).hi
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Op.inv q7 (Scale.R.val (unit b))
     let q9 := Tropic.Step.zero q7
     have q10 := Iff.mp (@RTrop.lt z.G 0 (unit b)) (@unit_pos _ qi1 m p d b)
     have q12 := fun (q5 : ¬Tropic.Good q7 true false q8) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) (Scale.R.val (unit b))) (¬Tropic.Good q7 true true (Scale.R.val (unit b))) (Tropic.Op.ltNot q7 q9 (Scale.R.val
       (unit b))) q10 (@Iff.mp _ _ (@Tropic.Step.inv_good q7 _ q8 rfl _ _) (@Tropic.Step.sign_cover q7 q8 q5))
     let q13 := Scale.R.val q4
     let q14 := q13 / Scale.R.val (unit b)
     have q15 := @Sub.leak_nonneg z.G (Input.sig z) m.C (pow p.V A.ix) ((Sector.pow b.n A.ix).lo) ((Sector.pow b.s A.ix).hi)
     have q16 := @Iff.mp _ (Tropic.Good q7 true false q13) (@RTrop.le z.G 0 q4) q15
     have q17 := Tropic.Step.prod_sign q7 q13 q8 q14 (Tropic.Op.divRow q7 q13 (Scale.R.val (unit b))) false false q16 (Classical.byContradiction q12)
     let q19 : (Hy ℝ) := hnatCast (hcard A.ix)
     let q20 := Scale.R.val (Scale.res z.G q19)
     let q22 := Q 510000000
     have q24 := fun (q21 : Tropic.Good q7 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q7 true true q22) (Tropic.Op.ltNot q7 q9 q22) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q22 true q21)
     let q25 := Tropic.Step.one q7
     have q26 := Tropic.Step.cmp_link q7 (Scale.v XTR.ledgerD) q22 q25 (@And.right _ _ (@QS_cmp _)) q24
     let q27 := q19 - q20
     have q28 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q25) (Tropic.fork q7 1 (fun h => q22) fun h => q14)) (Tropic.fork q7 3 (fun h => q19) (Tropic.fork q7 4 (fun h => q20) fun h =>
       q27)) }) 0 q25 9 rfl rfl
     have q29 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q25) (Tropic.fork q7 1 (fun h => q22) fun h => q14)) (Tropic.fork q7 3 (fun h => q19) (Tropic.fork q7 4 (fun h => q20) fun h =>
       q27)) }) 2 q14 9 rfl rfl
     have q30 := Tropic.X.G.upper q7 (XRTrop.residue z.G) q14 (XRTrop.val z.G (q4 / unit b)) (@Eq.refl Bool true)
     have q32 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Scale.v XTR.ledgerD) (Scale.v z.G))
     have q34 := Tropic.checked q7 ({ base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q25) (Tropic.fork q7 1 (fun h => q22) fun h => q14)) (Tropic.fork q7 3 (fun h => q19) (Tropic.fork q7 4 (fun h => q20) fun h => q27)) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 9 2))))) 9 rfl rfl
     let q43 := Tropic.Step.two q7
     have q44 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q25) (Tropic.fork q7 1 (fun h => q22) fun h => q14)) (Tropic.fork q7 3 (fun h => q19) (Tropic.fork q7 4 (fun h => q20) fun h =>
       q27)) }) 1 q22 9 rfl rfl
     have q45 := @Iff.mp _ (¬Tropic.Cmp q7 q43 q22 q25) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q46 := Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q28 (@And.right _ _ (@QS_cmp _)) q24 (@Tropic.Mag.rightMark q7 _ q43 _ (@Tropic.Mag.rootMark q7 _))
     have q47 := Tropic.checked q7 ({ base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q25) (Tropic.fork q7 1 (fun h => q22) fun h => q14)) (Tropic.fork q7 3 (fun h => q19) (Tropic.fork q7 4 (fun h => q20) fun h => q27)) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 9 1))))) 9 rfl rfl
     have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q44 q45 q26 _ q46 q47
     have q51 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q25) (Tropic.fork q7 1 (fun h => q22) fun h => q14)) (Tropic.fork q7 3 (fun h => q19) (Tropic.fork q7 4 (fun h => q20) fun h =>
       q27)) }) 4 q20 9 rfl rfl
     have q52 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 q43 (Scale.v XTR.ledgerD))
     let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
     have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q62 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
     have q63 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q64 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) q59
     have q65 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q63 q64
     have q66 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q19 q20) (Tropic.X.NF.atom q7 q19) (Tropic.X.NF.atom q7 q20) q65
     have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q69 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q62)
     have q70 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q68 q69
     have q76 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Scale.v XTR.ledgerD) (Scale.v z.G))
     have q84 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q62
     have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 16, 0⟩) (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) q84 rfl
     have q86 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))
     have q87 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) q13 _ _ _ 1 q86
     have q88 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 (@Eq.refl Bool true)
     have q89 := Tropic.X.NF.mul _ q13 _ q14 _ _ _ (Tropic.Op.divRow q7 q13 (Scale.R.val (unit b))) (Tropic.X.NF.atom q7 q13) (Tropic.X.NF.atom q7 q8) q88
     have q90 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
     have q91 := Tropic.Op.subRow q7 q14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 16) q20)
     have q92 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q84 rfl
     have q93 := Tropic.X.NF.scale q7 q20 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 16) q20) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q62) (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q7) (⟨16, 0, 0⟩) q62) 0 16 15 0 rfl (@Tropic.Op.scaleMul q7 _ q20 _ 1 16 rfl (@Tropic.Op.castRow q7 16)) (Tropic.X.NF.atom q7 q20) q92
     have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q62 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
     have q95 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
     have q96 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q94 q95
     have q97 := @Iff.mp (Scale.R.val (q4 / unit b) ≤ Scale.R.val (16 * Scale.res z.G q19)) (@Tropic.Good q7 true true (@Tropic.Op.sub q7 q14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val z.G 16) q20))) (@Tropic.Op.leSub q7 q14 _) (@Iff.mp _ _ (@RTrop.le _ _ _) (@bound z qi1 m p _ q3 d b))
     have q98 := Tropic.X.D.good _ _ q14 _ _ _ (Tropic.X.NF.sub _ _ _ _ _ _ _ q91 q89 q93 q96) q97
     have q99 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
     have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q101 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q100 q94 q99
     have q102 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
     have q103 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q94 q102
     have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q13 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
       (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q108 := fun (q1 : ¬Scale.Mod XTR.ledgerD (Scale.R.val (q4 / unit b))) => have q31 := (Tropic.Step.cmp_z q7 (Scale.v XTR.ledgerD) q14 q25 q1 :); have q33 := (Tropic.Mag.weak q7
       ({ base := 9, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q25) (Tropic.fork q7 1 (fun h => q22) fun h => q14)) (Tropic.fork q7 3 (fun h => q19) (Tropic.fork q7 4 (fun h => q20) fun h => q27)) }) (Tropic.Mag.join q7
       (Scale.v XTR.ledgerD) (Scale.v z.G)) (Scale.v z.G) q14 (Tropic.Pack.spot (Nat.pow 9 2)) q29 q25 (Tropic.Pack.spot (Nat.pow 9 0)) q28 q30 q31 (Tropic.Mag.rightMark _ _ _ _ q32) :);
       have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q29 q1 q26 _ q33 q34 :); have q38 := (fun (q36 : ¬Tropic.Cmp q7 (Scale.v z.G) q19 q25) => have q37 := (Tropic.Mag.joinOut _ _ _ _ q35 (@Tropic.Mag.forceOut q7 _ _ _ q25 _ q28 q19 _
       (@Tropic.spot_intro q7 _ 3 q19 9 rfl rfl) q36 q26 _ (@Tropic.Mag.weak q7 _ _ _ q19 _ (@Tropic.spot_intro q7 _ 3 q19 9 rfl rfl) q25 _ q28 (@Scale.small_mod _ _ qi2) (@Tropic.Step.cmp_z q7 _ q19 q25 q36)
       (@Tropic.Mag.leftMark q7 _ _ _ q32)) (@Tropic.checked q7 _ _ 9 rfl (@Eq.refl Bool true))) :); (Tropic.Mag.finish _ _ q37 :) :); have q39 := (Tropic.Op.impApp _ _ (@Scale.res_approx z.G q19) (Classical.byContradiction q38) :);
       have q40 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v z.G) q25 q27) (@Iff.refl _) q39 :); have q75 := (Tropic.Mag.strong _ _ (Tropic.Mag.join q7 (Scale.v XTR.ledgerD) (Scale.v z.G)) _ _ _ q28 _ _ q29 q1 q26 :); have q82 := (fun
       (q18 : Tropic.Promo q7 true q14 q20) => have q49 := (Tropic.Step.cmp_link _ q43 _ _ (Tropic.Step.promo_cmp _ _ _ _ q18) q31 :); have q53 := (Tropic.Mag.weak _ _ _ q43 _ _ q29 _ _ q51 (Tropic.Step.promo_cmp _ _ _ _ q18) q31
       (Tropic.Mag.leftMark _ _ _ _ q52) :); have q58 := (fun (q42 : Tropic.Cmp q7 q43 q20 q19) => have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 3 q19 9 rfl rfl) _ _ q28 (@Scale.small_mod _ _ qi2)
       (Tropic.Step.cmp_link _ _ _ _ q42 q49) (@Tropic.Mag.rightMark q7 _ q43 _ (@Tropic.Mag.rootMark q7 _)) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (@Tropic.spot_intro q7 _ 3 q19 9 rfl rfl) q42 q49
       (Tropic.Mag.leftMark _ _ _ _ q52) :); have q55 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q53 _ q54) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q28 _ _ q29 q1 q26 _ q55 (@Tropic.checked q7 _ _ 9 rfl
       (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q56) :) :); have q60 := (Tropic.X.D.small q7 true q20 true q19 q59 (Tropic.X.NF.atom q7 q19) q58 :); have q73 := (fun
       (q41 : ¬Tropic.Promo q7 false q20 q27) => have q67 := (Tropic.X.D.lack q7 q20 false q27 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q62)) q66 q41 :);
       have q71 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q60 q61) q67 q70 :); have q72 := (Tropic.X.D.doneNeg _ _ _ _ _ q71 (Tropic.X.NF.atom q7 q20) q63 :); (Tropic.Step.promo_sign _ _ _ _ q18 q72 :) :);
       have q74 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73) :); have q77 := (Tropic.Mag.weak _ _ _ q43 _ _ q29 _ _ q51 (Tropic.Step.promo_cmp _ _ _ _ q18) q31 q76 :); have q78 := (Tropic.Mag.weak _ _ _ q43 _ _ q51 _ _
       (@Tropic.spot_intro q7 _ 5 q27 9 rfl rfl) q74 q49 q76 :); have q79 := (Tropic.Mag.plus _ _ _ _ q75 _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q7 _ 5 q27 9 rfl rfl) _ _ q28 q40 (Tropic.Step.cmp_link _ q43 _ _ q74 q49) _ q79 (@Tropic.checked q7 _ _ 9 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q80) :) :);
       have q83 := (Tropic.X.D.lack q7 q14 true q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q62) (@Tropic.X.NF.atom q7 _) q82 :); have q104 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q83 q85)
       (Tropic.X.D.negate _ _ _ _ _ q98 q101) q103 :); have q106 := (Tropic.Step.sign_zero _ _ q17 (Tropic.X.D.doneNeg _ _ _ _ _ q104 q89 q105) :); (Tropic.Step.cmp_z q7 (Scale.v XTR.ledgerD) q14 q25 q1 q106 :)
     exact Classical.byContradiction q108)
  width t u _ := by
    rw [w.dim_post A t,w.dim_post A u]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ qi2 qi3 _
     have q2 := @wire_small _ qi1 A
     have q3 := Input.instLightGMarks z
     let q4 := Sub.leak qi3.lo qi2.hi
     let q5 := Scale.R.val (length b qi3 - length b qi2) - Scale.R.val (q4 / unit b)
     let q6 := max 0 q5
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Tropic.Step.two q9
     let q12 := Tropic.Op.sub q9 q6 (Tropic.Step.zero q9)
     let q14 := Tropic.Step.one q9
     have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
     have q17 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 0) (Ej 5) q14) (@Iff.refl _) q16
     have q18 := Tropic.Step.cmp_link q9 (Scale.v compileScale) (Ej 5) q14 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q17)
     have q19 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q20 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) _ (Tropic.Op.subRow q9 q6 (Tropic.Step.zero q9)) (Tropic.X.NF.atom q9 q6) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q9)) q19
     let q25 := Scale.R.val q4
     let q26 := Tropic.Op.inv q9 (Scale.R.val (unit b))
     let q27 := q25 / Scale.R.val (unit b)
     have q28 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     have q29 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q25 _ _ _ 1 q28
     have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
     have q31 := Tropic.X.NF.mul _ q25 _ q27 _ _ _ (Tropic.Op.divRow q9 q25 (Scale.R.val (unit b))) (Tropic.X.NF.atom q9 q25) (Tropic.X.NF.atom q9 q26) q30
     let q32 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (length b qi3)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     let q33 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (length b qi2)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     let q34 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q25 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     have q35 := Tropic.Op.subRow q9 (Scale.R.val (length b qi3) - Scale.R.val (length b qi2)) q27
     have q36 := Tropic.Op.subRow q9 (Scale.R.val (length b qi3)) (Scale.R.val (length b qi2))
     have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (length b qi2)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q38 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q32
     have q39 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q37 q38
     have q40 := Tropic.X.NF.sub _ _ _ _ _ _ _ q36 (Tropic.X.NF.atom q9 (Scale.R.val (length b qi3))) (Tropic.X.NF.atom q9 (Scale.R.val (length b qi2))) q39
     have q41 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q32 q33
     have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q43 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q32
     have q44 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q42 q43
     have q45 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q44 q41
     have q46 := Tropic.X.NF.sub q9 (Scale.R.val (length b qi3) - Scale.R.val (length b qi2)) q27 q5 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q32 q33) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q34) (@Cash.Proof.node
       (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q34) q32) q33) q35 q40 q31 q45
     have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (length b qi3)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q49 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
     have q50 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q47 q48 q49
     have q51 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (length b qi2)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q52 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q51 q19
     have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q54 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q50 q52 q53
     have q55 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q6 q5) (Tropic.X.NF.atom q9 q6) q46 q54
     have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q59 q51 q49
     have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q50 q60 q49
     have q63 := Tropic.Op.subRow q9 (max (Scale.R.val (length b qi3 - length b qi2) - Scale.R.val (q4 / unit b)) 0) q5
     have q64 := Tropic.X.NF.atom q9 (max (Scale.R.val (length b qi3 - length b qi2) - Scale.R.val (q4 / unit b)) 0)
     have q65 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (max (Scale.R.val (length b qi3 - length b qi2) - Scale.R.val
       (q4 / unit b)) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q66 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q50 q65
     have q67 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (max (Scale.R.val (length b qi3 - length b qi2) - Scale.R.val
       (q4 / unit b)) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q66 q51 q67
     have q69 := Tropic.X.D.good _ true q6 false _ _ (Tropic.X.NF.sub _ _ _ _ _ _ _ q63 q64 q46 q68) (Tropic.Op.maxX q9 q5 (Tropic.Step.zero q9))
     have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (max (Scale.R.val (length b qi3 - length b qi2) - Scale.R.val (q4 / unit b)) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q72 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (max (Scale.R.val (length b qi3 - length b qi2) - Scale.R.val (q4 / unit b)) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q73 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q34) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (length b qi3)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))))
     have q74 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q72 q73
     have q75 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q34) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (length b qi3)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q9) (Scale.R.val (length b qi2)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q76 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q74 q75
     have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (length b qi3)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q78 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q42 q77 q49
     have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q37 q79
     have q81 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q78 q80 q81
     have q84 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q92 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 0 (fun h => max (Scale.R.val (length b qi3 - length b qi2) - Scale.R.val (q4 / unit b)) 0) (Tropic.fork q9 1 (fun h => q14) fun h => q6) }) 0 (max (Scale.R.val
       (length b qi3 - length b qi2) - Scale.R.val (q4 / unit b)) 0) 7 rfl rfl
     have q93 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 0 (fun h => max (Scale.R.val (length b qi3 - length b qi2) - Scale.R.val (q4 / unit b)) 0) (Tropic.fork q9 1 (fun h => q14) fun h => q6) }) 1 q14 7 rfl rfl
     have q94 := @Tight.width _ qi1 _ _ _ q2 _ _ (@Little.Wire.small compileScale A) _ _ t u
     have q95 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v compileScale) q14 (max (Scale.R.val (length b qi3 - length b qi2) - Scale.R.val (q4 / unit b)) 0)) (@Iff.refl _) q94
     have q97 := Tropic.checked q9 ({ base := 7, env := Tropic.fork q9 0 (fun h => max (Scale.R.val (length b qi3 - length b qi2) - Scale.R.val (q4 / unit b)) 0) (Tropic.fork q9 1 (fun h => q14) fun h => q6) }) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
     have q99 := fun (q1 : ¬Scale.Tiny compileScale q6) => have q15 := (fun (q13 : ¬Tropic.Cmp q9 (Scale.v compileScale) q14 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q13) :); have q23 := (fun (q11 : ¬Tropic.Cmp q9 q10 q6 q12) =>
       have q21 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q20 q11) (Tropic.X.NF.atom q9 q6) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18 q21 :) :);
       have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18 :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q24 :); have q57 := (Tropic.Op.maxComp q9 (Tropic.Step.zero q9) q5 q56 :);
       have q58 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 q6 q5) true q57 :); have q62 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q55 q58) q61 :); have q90 := (fun (q7 : ¬Tropic.Cmp q9 q10 q6 (max (Scale.R.val
       (length b qi3 - length b qi2) - Scale.R.val (q4 / unit b)) 0)) => have q71 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q64 q7) q70 :); have q83 := (Tropic.X.D.plus _ _ _ _ _ _ q62
       (Tropic.X.D.plus _ _ _ _ _ _ q71 q69 q76) q82 :); have q85 := (Tropic.X.D.doneNeg _ _ _ _ _ q83 (Tropic.X.NF.atom q9 q6) q84 :); have q86 := (Tropic.X.D.good _ _ q12 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (Tropic.X.NF.atom q9 q6) q85 :); have q87 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q86 q59) q20 q84 :); have q88 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxX q9 (Tropic.Step.zero q9) q5) q87 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q24 q88 :) :);
       have q91 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q90) q24 :); have q96 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ _ _ q14 _ q93 q6 _ (@Tropic.spot_intro q9 _ 2 q6 7 rfl rfl)
       (Classical.byContradiction q15) q18 (@Tropic.Mag.rootMark q9 _)) _ (@Tropic.Mag.weak q9 _ _ q10 q6 _ (@Tropic.spot_intro q9 _ 2 q6 7 rfl rfl) _ _ q92 (Classical.byContradiction q90) q24 (@Tropic.Mag.twoMark q9 _)) :);
       have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ q92 _ _ q93 q95 q91 _ q96 q97 :); (Tropic.Mag.finish _ _ q98 :)
     exact Classical.byContradiction q99)

/-- All windows are viable. -/
inductive Deliver (w : b.Port) : XTR.Recipient m.C
  | ok (A : Wire) [XTR.ledgerD.Small A.ix] (r : (w.vertical A).Window) :
      Deliver w r.obj r.Live

/-- Power of stone has its vertical lift; required IDC from Mill. -/
theorem equipped : XTR.Equipped w.stone w.Deliver where
  coarse := coarse
  fine := by (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1
              have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
              let q5 := Tropic.Step.one q4
              have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 5) q5) (@Iff.refl _) q2
              have q7 := Tropic.Step.cmp_link q4 (Scale.v compileScale) (Ej 5) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
              let q8 := Tropic.Step.cost q4 (Scale.v compileScale)
              let q9 := Tropic.Step.cost q4 (Scale.v z.G)
              have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v compileScale) fun h => q9)) (Tropic.fork q4 5
                (Tropic.fork q4 4 (fun h => Scale.v z.G) fun h => Ej 5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => Ej 50)) }) 6 (Tropic.Step.cost q4 (Ej 5)) 7 rfl rfl
              have q11 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Ej 0) (Ej 5))
              have q12 := Tropic.Mag.marked _ _ _ _ _ q10 (Tropic.Mag.rightMark _ _ _ _ q11)
              let q13 := Tropic.Step.two q4
              have q14 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v compileScale) fun h => q9)) (Tropic.fork q4 5
                (Tropic.fork q4 4 (fun h => Scale.v z.G) fun h => Ej 5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => Ej 50)) }) 5 (Ej 5) 7 rfl rfl
              have q15 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Ej 0) (Ej 5))
              have q16 := Tropic.Mag.weak _ _ _ q13 _ _ q14 _ _ q10 (Tropic.Step.cost_lb q4 (Ej 5)) (Tropic.Step.cmp_z _ _ _ _ q6) q15
              have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q5 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q12 _ q16)
              have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v compileScale) fun h => q9)) (Tropic.fork q4 5
                (Tropic.fork q4 4 (fun h => Scale.v z.G) fun h => Ej 5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => Ej 50)) }) 1 q5 7 rfl rfl
              have q19 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v compileScale) fun h => q9)) (Tropic.fork q4 5
                (Tropic.fork q4 4 (fun h => Scale.v z.G) fun h => Ej 5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => Ej 50)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 6)) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 7 5))))))) 7 rfl rfl
              have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q14 q6 q7 _ q17 q19
              have q21 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 50 rfl)
              have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 5) (Ej 50) q5) (@Iff.refl _) q21
              have q28 := fun (q26 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q26)
              have q35 := fun (q25 : Tropic.Cmp q4 q13 q9 q5) => have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q9 7 rfl rfl) _ _ q18 q25 q28 q15 :); have q30 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _
                (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q18))) _ q29 :); have q31 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q9 7 rfl rfl) _ q30 (@Tropic.checked q4 _ _ 7 rfl rfl) :);
                have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 7 _ 7 rfl rfl) _ _ q18 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q22) q31 :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _
                (@Tropic.spot_intro q4 _ 7 _ 7 rfl rfl) q22 q7 _ q32 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q33) :)
              have q36 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_ub _ _ q35) q28
              have q40 := fun (q38 : Tropic.Good q4 false false q8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
              have q46 := fun (q37 : Tropic.Cmp q4 q13 q8 q5) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q8 7 rfl rfl) _ _ q18 q37 q40 (Tropic.Mag.twoMark q4 (Ej 0)) :); have q42 := (Tropic.Mag.plus _ _ _ _
                (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q18))) _ q41 :); have q43 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q8 7 rfl rfl) _ q42
                (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q18 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6) q43 :);
                have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q14 q6 q7 _ q44 (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :)
              have q47 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v compileScale) fun h => q9)) (Tropic.fork q4 5
                (Tropic.fork q4 4 (fun h => Scale.v z.G) fun h => Ej 5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => Ej 50)) }) 0 q8 7 rfl rfl
              have q48 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v compileScale) fun h => q9)) (Tropic.fork q4 5
                (Tropic.fork q4 4 (fun h => Scale.v z.G) fun h => Ej 5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => Ej 50)) }) 2 (Scale.v compileScale) 7 rfl rfl
              have q49 := Tropic.Mag.weak _ _ _ q13 _ _ q47 _ _ q48 (Tropic.Step.cost_ub _ _ q46) q40 q15
              have q50 := Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q4 _ _ _ _ _ q48 q5 _ q18 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q4 q13 q8 _ (Tropic.Step.cost_ub _ _ q46) q40) (Tropic.Mag.rightMark _ _ _ _ q11))
              have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q18))) _ q50
              have q52 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q8 7 rfl rfl) _ q51 (@Tropic.checked q4 _ _ 7 rfl rfl)
              have q58 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v compileScale) fun h => q9)) (Tropic.fork q4 5
                (Tropic.fork q4 4 (fun h => Scale.v z.G) fun h => Ej 5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => Ej 50)) }) 7 (Ej 50) 7 rfl rfl
              have q59 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v compileScale) fun h => q9)) (Tropic.fork q4 5
                (Tropic.fork q4 4 (fun h => Scale.v z.G) fun h => Ej 5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 (Ej 5)) fun h => Ej 50)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))))) 7 rfl rfl
              have q62 := fun (q1 : ¬compileScale < z.G) => have q24 := (fun (q23 : ¬Tropic.Cmp q4 (Scale.v compileScale) (Scale.v z.G) q5) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _
                (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) _ _ q18 (Classical.byContradiction q24) q36 q52 :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.weak q4 _ _ q13 q9 _ (@Tropic.spot_intro q4 _ 3 q9 7 rfl rfl) _ _
                (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (Tropic.Step.cost_ub _ _ q35) q28 q15) :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q18))) _ q54 :);
                have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q9 7 rfl rfl) _ q55 (@Tropic.checked q4 _ _ 7 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 7 _ 7 rfl rfl) _ _ q18
                (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q22) q56 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q58 q22 q7 _ q57 q59 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q60) :)
              exact Classical.byContradiction q62)
  issues I _ _ := by
    have : XTR.ledgerD.Small (coil I).ix :=
      ⟨(coil I).small.finite, by rw [coil_count]; exact XTR.ledgerD.small_mod I⟩
    rw [show (Πₕ _ : I, w.stone) = w.room (coil I) from w.room_coil]
    exact ⟨_,w.vertical (coil I), m.idc _ _ (Regime.age (z := z)), Deliver.ok _⟩
