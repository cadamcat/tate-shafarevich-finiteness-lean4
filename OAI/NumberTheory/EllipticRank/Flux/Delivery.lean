-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Flux.Vertical
public import OAI.NumberTheory.EllipticRank.Flux.Template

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
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

/-- Sector in a compiled-size power with all required intermediate cuts.
The normalized sum (over this menu) of fee gains is controlled exactly. -/
def Delivery (t : Template m.C) :=
  ∃ (I : NSA.Obj.{0}) (_ : compileScale.Small I) (_ : z.G.Small I)
    (s : (p.V.pow I).Sector) (u : t.N → s.obj.Sub),
    Legal u ∧
    (p.deck I).Safe s.lo ∧
    (p.deck I).Safe s.hi ∧
    (∀ i, (p.deck I).Safe (s.up (t.emit u i))) ∧
    t.penalty u ≤ 0 ∧
    1 / tier z 7 ≤ s.obj.dim ∧
    d.D (p.deck I) s.hi - d.D (p.deck I) s.lo ≤ 2*s.obj.dim

namespace Band.Port

attribute [local instance] wire_small
variable {d} {b : d.Band} (w : b.Port)

/-- Template gives a trial on a window with signals Live;
  the aggregate price increase is limited by `Tight.cash` there. -/
theorem delivery (o : XTR.Output w.Deliver) (t : Template m.C) :
    d.Delivery t := by
  obtain ⟨V,P,u,q,l,a,f⟩ := t.lift w.Deliver o
  cases q with
  | @ok A _ r =>
    have lx : b.Tight r.L := r.tight_L
    have hx : b.Tight r.H := r.tight_H
    have v : ¬ XTR.ledgerD.Tiny (b.length r.H - b.length r.L).val := by
      rw [← w.dim_post A hx,← w.dim_post A lx]
      exact r.large
    have lt : b.length r.L < b.length r.H := by (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1 qi2
                                                 have q2 := @wire_small _ qi1 A
                                                 have q3 := Input.instLightGMarks z
                                                 have q4 := @high _ qi1
                                                 let q5 := length b r.L
                                                 let q6 := length b r.H
                                                 have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                 let q9 := Scale.R.val q5
                                                 let q10 := Scale.R.val q6
                                                 let q13 := Tropic.Op.sub q8 q10 q9
                                                 let q14 := Tropic.Op.sub q8 q9 q10
                                                 let q16 := Tropic.Step.one q8
                                                 have q18 := fun (q15 : ¬Tropic.Cmp q8 (Scale.v XTR.ledgerD) q16 q13) => @Iff.mp _ (¬¬Grow (Scale.v XTR.ledgerD) 1 (Scale.R.val (q6 - q5))) (@Iff.refl _) v (@Iff.mpr _ _ (@Iff.refl _) q15)
                                                 let q20 := Q 510000000
                                                 have q22 := fun (q19 : Tropic.Good q8 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q8 true true q20) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q20) (@And.left _ _ (@Q_large _))
                                                   (Tropic.Step.of_zero q8 q20 true q19)
                                                 have q23 := Tropic.Step.cmp_link q8 (Scale.v XTR.ledgerD) q20 q16 (@And.right _ _ (@QS_cmp _)) q22
                                                 have q24 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
                                                   (⟨1, 0, 0⟩) rfl
                                                 have q25 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1)
                                                   (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
                                                 have q26 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q24 q25
                                                 have q27 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q9 q10) (Tropic.X.NF.atom q8 q9) (Tropic.X.NF.atom q8 q10) q26
                                                 have q28 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
                                                   (⟨0, 1, 0⟩) rfl
                                                 have q29 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
                                                 have q30 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q24 q28 q29
                                                 have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
                                                   (⟨1, 0, 0⟩) rfl
                                                 have q33 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q10 (nat_lit 1)
                                                   (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
                                                 have q34 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q32 q33
                                                 have q35 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q10 q9) (Tropic.X.NF.atom q8 q10) (Tropic.X.NF.atom q8 q9) q34
                                                 have q37 := fun (q12 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) q13 q14) => have q31 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q27 q12) q30 :);
                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q23 (Tropic.X.D.donePos _ _ _ _ q31 q35) :)
                                                 have q38 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q23
                                                 have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
                                                   (⟨0, 1, 0⟩) rfl
                                                 have q41 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q40 q32 q29
                                                 have q43 := @Iff.mp _ (Tropic.Good q8 true true q14) (Tropic.Op.leSub q8 q9 q10) (@Iff.mp _ _ (@RTrop.le _ q5 q6) (@Tight.mono z qi1 m p _ q2 d b _ _ (@Little.Wire.small _ A) lx hx
                                                   (@XTR.Vertical.Window.ord _ _ _ _ _ _ _ _ _ _ r)))
                                                 have q46 := fun (q11 : Tropic.Op.le q8 q10 q9) => have q39 := (@Iff.mp _ (Tropic.Good q8 true true q13) (Tropic.Op.leSub q8 q10 q9) q11 :); have q42 := (Tropic.X.D.negate _ _ _ _ _
                                                   (Tropic.X.D.good _ _ q14 _ _ _ q35 q39) q41 :); have q44 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q42 q27) q43 :);
                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q38 q44 :)
                                                 have q47 := Iff.mpr (@RTrop.lt compileScale q5 q6) (Iff.mpr (Tropic.Op.ltNot q8 q9 q10) q46)
                                                 exact Classical.byContradiction (fun (q1 : ¬q5 < q6) => q1 q47))
    refine ⟨A.ix,A.small,wire_small A,r.L.through r.H,u,l,lx.safe_hi,hx.safe_lo.sup lx.safe_hi,
      fun i => ?_,f,?_,?_⟩
    · obtain ⟨x,k,_,_,e⟩ := a i
      apply Eq.mp (congrArg (p.deck A.ix).Safe e)
      change b.Tight x at k
      exact (Tight.safe_lo k).sup lx.safe_hi
    · have h := lx.width hx
      unfold unit at h
      rw [Sector.through_dim]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       have q2 := Input.instLightGMarks z
       have q3 := @wire_small _ qi1 A
       have q4 := @high _ qi1
       let q5 := Sub.leak r.H.lo r.L.hi
       have q6 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 7) 14 rfl)
       have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
       let q9 := Ej 7
       let q10 := Tropic.Step.one q8
       have q11 := @Iff.mp _ (¬Tropic.Cmp q8 q9 (Ej 14) q10) (@Iff.refl _) q6
       have q12 := Tropic.Step.cmp_link q8 (Scale.v payScale) (Ej 14) q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
       let q13 := Tropic.Step.two q8
       let q14 := Tropic.Mag.join q8 q13 (Ej 5)
       let q15 := Tropic.Mag.join q8 q14 (Ej 6)
       let q16 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 q9) (Ej 14)) (Scale.v z.G)
       let q17 := Tropic.Step.cost q8 (Scale.v compileScale)
       let q18 := Tropic.Step.cost q8 (Scale.v XTR.ledgerD)
       let q19 := Q 510000000
       let q20 := Scale.R.val (Scale.res z.G q9)
       let q21 := q9 - q20
       let q22 := Tropic.Op.inv q8 q20
       let q23 := Tropic.Op.mul q8 q22 q9
       let q24 := Tropic.Step.cost q8 (Scale.v (EjS 6))
       let q25 := Scale.R.val (length b r.H)
       let q26 := Scale.R.val (length b r.L)
       let q27 := q25 - q26
       let q28 := Scale.R.val (step b)
       let q29 := Tropic.Op.mul q8 q27 q28
       let q30 := Scale.R.val (length b r.H - length b r.L)
       let q31 := q30 - Scale.R.val (q5 / (step b / 2))
       let q32 := max q31 0
       let q33 := Tropic.Op.mul q8 q28 q32
       have q34 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                             (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                             Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h =>
         q33)))) }) 1 q10 19 rfl rfl
       have q35 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q34)
       let q38 := Tropic.Step.zero q8
       have q40 := fun (q37 : Tropic.Good q8 false false q19) => @Iff.mp (0 < q19) (¬Tropic.Good q8 true true q19) (Tropic.Op.ltNot q8 q38 q19) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q19 true q37)
       have q41 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_lb q8 q19) q40
       have q45 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                             (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                             Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) }) 5
         (Tropic.Step.cost q8 q19) 19 rfl rfl
       have q48 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                             (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                             Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h =>
         q33)))) }) 6 q19 19 rfl rfl
       have q49 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q19 q10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
       have q50 := Tropic.checked q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3 (fun h =>
                                          q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                          Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) })
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))) 19 rfl rfl
       have q52 := fun (q36 : Tropic.Cmp q8 q13 (Tropic.Step.cost q8 q19) q10) => have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 5 _ 19 rfl rfl) _ _ q34 q36 q41 (Tropic.Mag.rootMark q8 q13) :);
         have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q13 _ q35) _ q42 :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 5 _ 19 rfl rfl) _ q43 (@Tropic.checked q8 _ _ 19 rfl rfl) :);
         have q46 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q45 q44) _ (@Tropic.Mag.weak q8 _ q13 q13 q19 _ (@Tropic.spot_intro q8 _ 6 q19 19 rfl rfl) _ _ q45 (Tropic.Step.cost_lb q8 q19) q40 (Tropic.Mag.rootMark q8 q13)) :);
         have q47 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q13 _ (Tropic.Mag.ofOne _ _ _ q34)) _ q46 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q48 q49 q12 _ q47 q50 :); (Tropic.Mag.finish _ _ q51 :)
       have q53 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q16 _ _ (@Tropic.Mag.leftMark q8 q16 _ _ (@Tropic.Mag.rootMark q8 q16)))
       have q54 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q53)
       have q55 := Tropic.Mag.weak _ _ _ q13 _ _ q45 _ _ q48 (Tropic.Step.cost_ub _ _ q52) q41 q54
       have q59 := fun (q57 : Tropic.Good q8 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q57)
       have q65 := fun (q56 : Tropic.Cmp q8 q13 q18 q10) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 3 q18 19 rfl rfl) _ _ q34 q56 q59 (Tropic.Mag.rootMark q8 q13) :); have q61 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.ofUnit q8 _ q13 _ q35) _ q60 :); have q62 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 3 q18 19 rfl rfl) _ q61 (@Tropic.checked q8 _ _ 19 rfl rfl) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q34
         (@And.right _ _ (@QS_cmp _)) q40 q62 :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q48 q49 q12 _ q63 (@Tropic.checked q8 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :)
       have q66 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                             (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                             Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h =>
         q33)))) }) 3 q18 19 rfl rfl
       have q67 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                             (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                             Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) }) 4
         (Scale.v XTR.ledgerD) 19 rfl rfl
       have q68 := Tropic.Mag.weak _ _ _ q13 _ _ q66 _ _ q67 (Tropic.Step.cost_ub _ _ q65) q59 q54
       have q69 := Tropic.Step.cmp_link _ q13 _ _ (Tropic.Step.cost_ub _ _ q65) q59
       have q73 := fun (q71 : Tropic.Good q8 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q71)
       have q83 := fun (q70 : Tropic.Cmp q8 q13 q17 q10) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q17 19 rfl rfl) _ _ q34 q70 q73 (Tropic.Mag.rootMark q8 q13) :); have q75 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.ofUnit q8 _ q13 _ q35) _ q74 :); have q76 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q17 19 rfl rfl) _ q75 (@Tropic.checked q8 _ _ 19 rfl rfl) :);
         have q77 := (Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ q34 coarse q69 q76 :); have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q13 q13 q18 _ q66 _ _ q67 (Tropic.Step.cost_ub _ _ q65) q59 (Tropic.Mag.rootMark q8 q13)) _ q77 :);
         have q79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q13 _ q35) _ q78 :); have q80 := (Tropic.Mag.forceMark _ _ _ _ _ q66 _ q79 (@Tropic.checked q8 _ _ 19 rfl rfl) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q34
         (@And.right _ _ (@QS_cmp _)) q40 q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q48 q49 q12 _ q81 (@Tropic.checked q8 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :)
       have q84 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                             (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                             Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h =>
         q33)))) }) 0 q17 19 rfl rfl
       have q85 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                             (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                             Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) }) 2
         (Scale.v compileScale) 19 rfl rfl
       have q86 := Tropic.Mag.weak _ _ _ q13 _ _ q84 _ _ q85 (Tropic.Step.cost_ub _ _ q83) q73 q54
       have q87 := Tropic.Mag.plus _ _ _ _ q86 _ (@Tropic.Mag.weak q8 _ q16 _ _ _ q85 q10 _ q34 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q8 q13 q17 _ (Tropic.Step.cost_ub _ _ q83) q73) (@Tropic.Mag.rightMark q8 q16 q13 _
         (Tropic.Mag.leftMark _ _ _ _ q53)))
       have q88 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q35) _ q87
       have q89 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q17 19 rfl rfl) _ q88 (@Tropic.checked q8 _ _ 19 rfl rfl)
       have q90 := Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ q34 coarse q69 q89
       have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q35) _ (Tropic.Mag.plus _ _ _ _ q68 _ q90)
       have q92 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 3 q18 19 rfl rfl) _ q91 (@Tropic.checked q8 _ _ 19 rfl rfl)
       have q93 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q34 (@And.right _ _ (@QS_cmp _)) q40 q92
       have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q35) _ (Tropic.Mag.plus _ _ _ _ q55 _ q93)
       have q95 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 5 _ 19 rfl rfl) _ q94 (@Tropic.checked q8 _ _ 19 rfl rfl)
       have q96 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q45 q95) _ (@Tropic.Mag.weak q8 _ q16 q13 q19 _ q48 _ _ q45 (Tropic.Step.cost_lb q8 q19) q40 q54)
       have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 1 q10 19 rfl rfl))) _ q96
       have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q48 q49 q12 _ q97 q50
       have q99 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
       have q100 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 5) (Ej 6) q10) (@Iff.refl _) q99
       have q101 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                              (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                              Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) }) 7
         (Ej 6) 19 rfl rfl
       have q102 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                              (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                              Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) }) 8
         (Tropic.Step.cost q8 (Ej 6)) 19 rfl rfl
       have q103 := Tropic.Mag.weak _ _ _ q13 _ _ q101 _ _ q102 (Tropic.Step.cost_lb q8 (Ej 6)) (Tropic.Step.cmp_z _ _ _ _ q100) q54
       have q104 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ q16 _ _ (@Tropic.spot_intro q8 _ 8 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 q16 q14 _ q53)) _ q103
       have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q16 _ (Tropic.Mag.ofOne _ _ _ q34)) _ q104
       have q106 := Tropic.checked q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3 (fun h =>
                                           q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                           Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) })
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) 19 rfl rfl
       have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q101 q100 q12 _ q105 q106
       have q108 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q16 _ _ (@Tropic.Mag.leftMark q8 q16 _ _ (@Tropic.Mag.rootMark q8 q16)))
       have q109 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                              (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                              Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) }) 10
         (Tropic.Step.cost q8 q9) 19 rfl rfl
       have q110 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 7 rfl)
       have q111 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 6) q9 q10) (@Iff.refl _) q110
       have q112 := Tropic.Mag.weak _ _ _ q13 _ _ (@Tropic.spot_intro q8 _ 9 q9 19 rfl rfl) _ _ q109 (Tropic.Step.cost_lb q8 q9) (Tropic.Step.cmp_z _ _ _ _ q111) q54
       have q113 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q109 q108) _ q112
       have q114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q16 _ (Tropic.Mag.ofOne _ _ _ q34)) _ q113
       have q115 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                              (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                              Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) }) 9 q9 19 rfl rfl
       have q116 := Tropic.checked q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3 (fun h =>
                                           q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                           Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) })
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))))) 19 rfl rfl
       have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q115 q111 q12 _ q114 q116
       have q118 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q107) q117
       have q119 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                              (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                              Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) }) 12
         (Tropic.Step.cost q8 (Ej 14)) 19 rfl rfl
       have q120 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q16 _ _ (@Tropic.Mag.rootMark q8 q16))
       have q121 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q119 q120) _ (@Tropic.Mag.weak q8 _ q16 q13 _ _ (@Tropic.spot_intro q8 _ 11 _ 19 rfl rfl) _ _ q119 (@Tropic.Step.cost_lb q8 _) (Tropic.Step.cmp_z _ _ _ _ q11) q54)
       have q122 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q16 _ (Tropic.Mag.ofOne _ _ _ q34)) _ q121
       have q123 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q8 _ 11 _ 19 rfl rfl) q11 q12 _ q122 (@Tropic.checked q8 _ _ 19 rfl rfl)
       have q124 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 50 rfl)
       have q125 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 14) (Ej 50) q10) (@Iff.refl _) q124
       have q126 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 13 _ 19 rfl rfl) _ _ q34 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q125) (@Tropic.Mag.rightMark q8 q16 _ _ (@Tropic.Mag.rootMark q8 q16))
       have q127 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                              (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                              Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) }) 13
         (Ej 50) 19 rfl rfl
       have q128 := Tropic.checked q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3 (fun h =>
                                           q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                           Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) })
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 13))))) 19 rfl rfl
       have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q127 q125 q12 _ q126 q128
       have q130 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q118 q123) q129
       have q133 := fun (q131 : ¬Tropic.Cmp q8 (Scale.v z.G) q9 q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q8 q16 _ _ q130 (@Tropic.Mag.forceOut q8 _ q16 _ q10 _ q34 q9 _ q115 q131 q12 _ q114 q116))
       have q134 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q9) (Classical.byContradiction q133)
       have q135 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v z.G) q10 q21) (@Iff.refl _) q134
       have q140 := @RTrop.lt compileScale (length b r.L) (length b r.H)
       have q143 := fun (q139 : Tropic.Good q8 false false q27) => have q141 := (@Iff.mpr _ (Tropic.Good q8 true true q27) (Tropic.Op.leSub q8 q25 q26) (Tropic.Step.of_zero q8 q27 true q139) :);
         (Iff.mp (Tropic.Op.ltNot q8 q26 q25) (Iff.mp q140 lt) q141 :)
       have q145 := Iff.mp (@RTrop.lt z.G 0 (step b)) (@And.left _ _ (@step_size z qi1 m p d b))
       have q147 := fun (q144 : Tropic.Good q8 false false q28) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q28) (¬Tropic.Good q8 true true q28) (Tropic.Op.ltNot q8 q38 q28) q145 (Tropic.Step.of_zero q8 q28 true q144)
       have q150 := fun (q148 : ¬Tropic.Good q8 true false q27) => Iff.mp (Tropic.Op.ltNot q8 q26 q25) (Iff.mp q140 lt) (@Iff.mpr _ _ (Tropic.Op.leSub q8 q25 q26) (@Tropic.Step.sign_cover q8 q27 q148))
       have q153 := fun (q151 : ¬Tropic.Good q8 true false q28) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q28) (¬Tropic.Good q8 true true q28) (Tropic.Op.ltNot q8 q38 q28) q145 (Tropic.Step.sign_cover _ _ q151)
       have q154 := Tropic.Step.prod_sign _ _ _ q29 rfl _ _ (Classical.byContradiction q150) (Classical.byContradiction q153)
       let q155 := Scale.R.val q5
       have q156 := Tropic.Op.subRow q8 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 7))) q155
       have q157 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 7))) _ _ (Tropic.Op.divRow q8 q10 q20) (Tropic.Op.oneRow q8)
       have q158 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
       have q159 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 (@Eq.refl Bool true)
       have q160 := Tropic.X.NF.scale q8 q22 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩)
         (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22
         (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))) 0 1 0 0 (@Eq.refl Bool true) q157 (Tropic.X.NF.atom q8 q22) q159
       have q161 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q162 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       have q163 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q161 q162
       have q164 := Tropic.X.NF.sub _ _ _ _ _ _ _ q156 q160 (Tropic.X.NF.atom q8 q155) q163
       have q169 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q158 rfl
       have q170 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
       have q171 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q170 (@Eq.refl Bool true)
       have q172 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       have q173 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q169 q171 q172
       have q175 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q158 rfl
       have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q177 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       have q178 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q176 q177
       let q180 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q28 (@Scale.R.val z.G 2)
       let q181 := q155 / Scale.R.val (step b / 2)
       let q182 := Tropic.Op.inv q8 q180
       have q183 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
       have q184 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q155 _ _ _ 1 q183
       have q185 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q184 (@Eq.refl Bool true)
       have q186 := Tropic.X.NF.mul _ q155 _ q181 _ _ _ (Tropic.Op.divRow q8 q155 q180) (Tropic.X.NF.atom q8 q155) (Tropic.X.NF.atom q8 q182) q185
       let q187 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
       let q188 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
       let q189 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q187 q188
       let q190 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
       have q191 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q192 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) q188
       have q193 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q191 q192
       have q194 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q25 q26) (Tropic.X.NF.atom q8 q25) (Tropic.X.NF.atom q8 q26) q193
       have q195 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) q187 q188
       have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q197 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) q187
       have q198 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q196 q197
       have q199 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q198 q195
       have q200 := Tropic.X.NF.sub q8 q27 q181 q31 q189 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q190) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) q187
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q190)) q188) (Tropic.Op.subRow q8 q27 q181) q194 q186 q199
       have q201 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q202 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q203 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) q190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       let q204 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
       have q205 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q204)
       have q206 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q203 q205
       have q207 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q204)
       have q208 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q202 q206 q207
       have q209 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q208 q201 q205
       have q210 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q32 q31) (Tropic.X.NF.atom q8 q32) q200 q209
       have q211 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q204
       have q212 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q28 _ _ _ 1 q211
       have q213 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q212 rfl
       have q214 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q28 _ _ _ 1 q183
       have q215 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q155 _ _ _ 1 q214
       have q216 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q215 (@Eq.refl Bool true)
       have q217 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) q204)) (@Cash.Proof.leaf (Hy ℝ)
         (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q182 (nat_lit 1)
         (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))))
       have q218 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q213 q216 q217
       let q219 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
       have q220 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) q219
       have q221 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q26 _ _ _ 1 q220
       have q222 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q221 rfl
       have q223 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26 (nat_lit 1) q219)) (@Cash.Proof.node (Hy ℝ)
         (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) q204)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre
         (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))))
       have q224 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q222 q218 q223
       have q225 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q25 _ _ _ 1 q220
       have q226 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q225 rfl
       have q227 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26
         (nat_lit 1) q219)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) q204)) (@Cash.Proof.leaf (Hy ℝ)
         (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q182 (nat_lit 1)
         (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q25 (nat_lit 1) q219))
       have q228 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q224 q226 q227
       have q229 := Tropic.X.NF.mul _ q28 _ (Tropic.Op.mul q8 q28 (Tropic.Op.sub q8 q32 q31)) _ _ _ rfl (Tropic.X.NF.atom q8 q28) q210 q228
       have q230 := Tropic.Step.prod_sign _ _ (Tropic.Op.sub q8 q32 q31) (Tropic.Op.mul q8 q28 (Tropic.Op.sub q8 q32 q31)) rfl _ false (Classical.byContradiction q153) (Tropic.Op.maxX q8 q31 q38)
       have q232 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ _ q13 q18 _ q66 _ _ q67 (Tropic.Step.cost_ub _ _ q65) q59 (@Tropic.Mag.leftMark q8 _ q13 _ (@Tropic.Mag.rootMark q8 _))) _
         (@Tropic.Mag.weak q8 _ _ _ _ _ q67 q10 _ q34 coarse q69 (@Tropic.Mag.rightMark q8 _ q13 _ (@Tropic.Mag.rootMark q8 _)))
       have q233 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ q35) _ q232
       have q234 := Tropic.Mag.forceMark _ _ _ _ _ q66 _ q233 (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true))
       have q235 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q34 (@And.right _ _ (@QS_cmp _)) q40 q234
       have q236 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ _ q13 _ _ q45 q19 _ q48 (Tropic.Step.cost_ub _ _ q52) q41 (@Tropic.Mag.leftMark q8 _ q13 _ (@Tropic.Mag.rootMark q8 _))) _ q235
       have q237 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ q35) _ q236
       have q238 := Tropic.Mag.forceMark _ _ _ _ _ q45 _ q237 (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true))
       have q239 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q45 q238) _ (@Tropic.Mag.weak q8 _ _ q13 q19 _ q48 _ _ q45 (Tropic.Step.cost_lb q8 q19) q40 (@Tropic.Mag.leftMark q8 _ q13 _ (@Tropic.Mag.rootMark q8 _)))
       have q240 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (Tropic.Mag.ofOne _ _ _ q34)) _ q239
       have q241 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q48 q49 q12 _ q240 q50
       have q247 := fun (q245 : ¬Tropic.Cmp q8 (Scale.v XTR.ledgerD) q10 q27) => @Iff.mp _ (¬¬Grow (Scale.v XTR.ledgerD) 1 q30) (@Iff.refl _) v (@Iff.mpr _ _ (@Iff.refl _) q245)
       have q248 := Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q8 _ 20 q27 19 rfl rfl) (Classical.byContradiction q247) q12 q234
       let q249 := Tropic.Mag.join q8 q13 (Scale.v compileScale)
       have q250 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                              (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                              Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h =>
         q33)))) }) 20 q27 19 rfl rfl
       have q251 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                              (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                              Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h =>
         q33)))) }) 21 q28 19 rfl rfl
       have q252 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                              (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                              Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h =>
         q33)))) }) 22 q29 19 rfl rfl
       have q253 := Tropic.Mag.ofMul _ _ _ _ q250 _ _ q251 _ _ q252 (@Eq.refl (Hy ℝ) q29) (Tropic.Step.prod_nz q8 q27 q28 q29 rfl q143 q147)
       have q254 := Tropic.Mag.ofUnit _ _ q249 _ (Tropic.Mag.negUnit _ _ _ q253)
       have q259 := fun (q231 : Tropic.Cmp q8 q13 q29 q33) => have q244 := (fun (q242 : Tropic.Good q8 false false q32) => Tropic.Step.cmp_link _ _ _ _ q231 (Tropic.Step.prod_nz q8 q27 q28 q29 rfl q143 q147)
         (Tropic.Step.prod_right q8 q28 q32 q33 rfl q242) :); have q255 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q249 _ (@Tropic.Mag.ofMul q8 _ q28 _ q251 q32 _ (@Tropic.spot_intro q8 _ 23 q32 19 rfl rfl) q33 _
         (@Tropic.spot_intro q8 _ 24 q33 19 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q13 q29 q33 q231 (Tropic.Step.prod_nz q8 q27 q28 q29 rfl q143 q147)))) _ (@Tropic.Mag.weak q8 _ q249 q13 q29 _ q252 q33 _
         (@Tropic.spot_intro q8 _ 24 q33 19 rfl rfl) q231 (Tropic.Step.prod_nz q8 q27 q28 q29 rfl q143 q147) (@Tropic.Mag.leftMark q8 q249 q13 _ (@Tropic.Mag.rootMark q8 q249))) :); have q256 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.plus _ _ _ _ q248 _ q254) _ q255 :); have q257 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 23 q32 19 rfl rfl) _ _ q34 (@Iff.mp _ _ (@Iff.refl _) h) q244 _ q256 (@Tropic.checked q8 _ _ 19 rfl
         (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q241 q257) :)
       have q260 := Tropic.X.D.small _ true _ true _ _ (@Tropic.X.NF.mul q8 q28 q32 q33 _ _ _ rfl (Tropic.X.NF.atom q8 q28) (Tropic.X.NF.atom q8 q32) q213) q259
       have q261 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) q204) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q262 := Tropic.Op.flipMul q8 q28 (Tropic.Op.inv q8 2) q180 (Tropic.Op.divRow q8 q28 2)
       have q263 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
       have q264 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) q219
       have q265 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q264 rfl
       let q266 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q219
       have q267 := Tropic.X.NF.scale q8 q28 q180 q266 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q219) 1 1 0 1 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q262 q263) (Tropic.X.NF.atom q8 q28) q265
       let q268 := Tropic.Op.mul q8 q180 q182
       have q269 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q214 rfl
       have q270 := Tropic.X.NF.mul _ q180 _ q268 _ _ _ (@Eq.refl (Hy ℝ) q268) q267 (Tropic.X.NF.atom q8 q182) q269
       have q271 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q272 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q182
         (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
       have q273 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q271 q272
       have q274 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q268 q10) q270 (Tropic.X.NF.one q8) q273
       have q275 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q170 rfl
       have q276 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q8))))
       have q277 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q155 _ _ _ 1 q276
       have q278 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q277 (@Eq.refl Bool true)
       have q279 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
         (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q8) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))))
       have q280 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q275 q278 q279
       have q282 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q264 rfl
       have q286 := fun (q281 : ¬Tropic.Cmp q8 q13 q28 q180) => have q283 := (Tropic.X.D.small q8 false q28 false q180 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q219) q267 q281 :); have q284 := (Tropic.X.D.donePos _ _ _ _
         (Tropic.X.D.scale _ _ _ _ _ _ _ _ q283 q282) (Tropic.X.NF.atom q8 q28) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q28) (¬Tropic.Good q8 true true q28) (Tropic.Op.ltNot q8 q38 q28) q145
                                                                                       (Tropic.Step.of_zero q8 q28 true q284) :)
       have q287 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q286) q147
       let q288 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
       have q289 := Tropic.Step.of_zero _ (Tropic.Op.mul q8 (Tropic.Op.sub q8 q268 q10) q288) true (Tropic.X.clearEq q8 q180 q182 q288 rfl q287)
       have q290 := Tropic.X.D.good _ _ q29 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q274 rfl q280) q289
       have q291 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q8) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
       have q292 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q291 (@Eq.refl Bool true)
       have q293 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q170 rfl
       have q294 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28
         (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       have q295 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q292 q293 q294
       have q296 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) q204)) (@Cash.Proof.leaf (Hy ℝ)
         (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q182 (nat_lit 1)
         (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))))
       have q297 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28
         (nat_lit 1) q204)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q8) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1)
         (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       have q298 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q296 q297
       have q299 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q260 q261) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q290 q295) q298
       have q300 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q8))
       have q301 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q28 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q8) q182 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q302 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q261 q301 q300
       have q303 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26 (nat_lit 1) q219))
       have q304 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q302 q303
       have q305 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q25 (nat_lit 1) q219)) (@Cash.Proof.leaf (Hy ℝ)
         (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       have q306 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26 (nat_lit 1) q219)) (@Cash.Proof.node (Hy ℝ)
         (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q25 (nat_lit 1) q219)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) (@Cash.Proof.pre
         (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
       have q307 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q304 q305 q306
       have q308 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q29 false _ _ q229 q230) q299 q307
       have q309 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q155 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
       have q310 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q25 (nat_lit 1) q219))
       have q311 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q309 q310
       have q312 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26 (nat_lit 1) q219)) (@Cash.Proof.leaf (Hy ℝ)
         (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q25 (nat_lit 1) q219))
       have q313 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q311 q312
       have q314 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q26 _ _ _ 1 q264
       have q315 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q314 rfl
       have q316 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q25 _ _ _ 1 q264
       have q317 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q316 rfl
       have q318 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26 (nat_lit 1) q219)) (@Cash.Proof.leaf (Hy ℝ)
         (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q25 (nat_lit 1) q219))
       have q319 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q315 q317 q318
       have q320 := Tropic.X.NF.mul _ _ _ q29 _ _ _ (@Eq.refl (Hy ℝ) q29) q194 (Tropic.X.NF.atom q8 q28) q319
       have q321 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q26 (nat_lit 1) q219) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q322 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q25 (nat_lit 1) q219) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q323 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q321 q322 q300
       have q329 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q15)
       have q330 := Tropic.Mag.weak _ _ _ q13 _ _ q45 _ _ q48 (Tropic.Step.cost_ub _ _ q52) q41 (Tropic.Mag.leftMark _ _ _ _ q329)
       have q331 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q15 q13 q17 _ q84 _ _ q85 (Tropic.Step.cost_ub _ _ q83) q73 (Tropic.Mag.leftMark _ _ _ _ q329)) _ (@Tropic.Mag.weak q8 _ q15 _ _ _ q85 q10 _ q34 (@And.left _ _ (@EjS_cmp _))
         (@Tropic.Step.cmp_link q8 q13 q17 _ (Tropic.Step.cost_ub _ _ q83) q73) (@Tropic.Mag.rightMark q8 q15 q13 _ q329))
       have q332 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q15 _ q35) _ q331
       have q333 := Tropic.Mag.forceMark _ _ _ _ _ q84 _ q332 (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true))
       have q334 := Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ q34 coarse q69 q333
       have q335 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q15 q13 q18 _ q66 _ _ q67 (Tropic.Step.cost_ub _ _ q65) q59 (Tropic.Mag.leftMark _ _ _ _ q329)) _ q334
       have q336 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q15 _ q35) _ q335
       have q337 := Tropic.Mag.forceMark _ _ _ _ _ q66 _ q336 (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true))
       have q338 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q34 (@And.right _ _ (@QS_cmp _)) q40 q337
       have q339 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q15 _ q35) _ (Tropic.Mag.plus _ _ _ _ q330 _ q338)
       have q340 := Tropic.Mag.forceMark _ _ _ _ _ q45 _ q339 (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true))
       have q341 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q45 q340) _ (@Tropic.Mag.weak q8 _ q15 q13 q19 _ q48 _ _ q45 (Tropic.Step.cost_lb q8 q19) q40 (Tropic.Mag.leftMark _ _ _ _ q329))
       have q342 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q15 _ (Tropic.Mag.ofOne _ _ _ q34)) _ q341
       have q343 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q48 q49 q12 _ q342 q50
       have q344 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q15 _ (Tropic.Mag.ofOne _ _ _ q34)) _ (@Tropic.Mag.plus q8 _ q15 _ (@Tropic.Mag.marked q8 _ q15 _ _ q102 (@Tropic.Mag.rightMark q8 q15 q14 _
         (Tropic.Mag.rootMark q8 q15))) _ (@Tropic.Mag.weak q8 _ q15 q13 _ _ q101 _ _ q102 (Tropic.Step.cost_lb q8 (Ej 6)) (Tropic.Step.cmp_z _ _ _ _ q100) (Tropic.Mag.leftMark _ _ _ _ q329)))
       have q345 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q101 q100 q12 _ q344 q106
       have q348 := fun (q346 : ¬Tropic.Cmp q8 (Scale.v (EjS 6)) q10 q28) => @Iff.mp _ (¬¬Grow (Scale.v (EjS 6)) 1 q28) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@step_size z qi1 m p d b))) (@Iff.mpr _ _ (@Iff.refl _) q346)
       have q350 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q14 q13 q17 _ q84 _ _ q85 (Tropic.Step.cost_ub _ _ q83) q73 (@Tropic.Mag.leftMark q8 q14 q13 _ (@Tropic.Mag.rootMark q8 q14))) _
         (@Tropic.Mag.weak q8 _ q14 _ _ _ q85 q10 _ q34 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q8 q13 q17 _ (Tropic.Step.cost_ub _ _ q83) q73) (@Tropic.Mag.rightMark q8 q14 q13 _ (@Tropic.Mag.rootMark q8 q14)))
       have q351 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q14 _ q35) _ q350
       have q352 := Tropic.Mag.forceMark _ _ _ _ _ q84 _ q351 (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true))
       have q353 := Tropic.Mag.weak _ _ _ _ _ _ q67 _ _ q34 coarse q69 q352
       have q354 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q14 q13 q18 _ q66 _ _ q67 (Tropic.Step.cost_ub _ _ q65) q59 (@Tropic.Mag.leftMark q8 q14 q13 _ (@Tropic.Mag.rootMark q8 q14))) _ q353
       have q355 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q14 _ q35) _ q354
       have q356 := Tropic.Mag.forceMark _ _ _ _ _ q66 _ q355 (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true))
       have q357 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ q34 (@And.right _ _ (@QS_cmp _)) q40 q356
       have q358 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q14 q13 _ _ q45 q19 _ q48 (Tropic.Step.cost_ub _ _ q52) q41 (@Tropic.Mag.leftMark q8 q14 q13 _ (@Tropic.Mag.rootMark q8 q14))) _ q357
       have q359 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q14 _ q35) _ q358
       have q360 := Tropic.Mag.forceMark _ _ _ _ _ q45 _ q359 (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true))
       have q361 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q45 q360) _ (@Tropic.Mag.weak q8 _ q14 q13 q19 _ q48 _ _ q45 (Tropic.Step.cost_lb q8 q19) q40 (@Tropic.Mag.leftMark q8 q14 q13 _ (@Tropic.Mag.rootMark q8 q14)))
       have q362 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q14 _ (Tropic.Mag.ofOne _ _ _ q34)) _ q361
       have q363 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q48 q49 q12 _ q362 q50
       have q366 := fun (q364 : Tropic.Good q8 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q364)
       have q367 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q14)
       have q374 := fun (q349 : Tropic.Cmp q8 q13 q24 q10) => have q368 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 18 q24 19 rfl rfl) _ _ q34 q349 q366 q367 :); have q369 := (Tropic.Mag.plus _ _ _ _
         (@Tropic.Mag.ofUnit q8 _ q14 _ q35) _ q368 :); have q370 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 18 q24 19 rfl rfl) _ q369 (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true)) :);
         have q371 := (Tropic.Mag.weak _ _ _ _ _ _ q101 _ _ q34 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q100) q370 :); have q372 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q101 q100 q12 _ q371
         (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q363 q372) :)
       have q375 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                              (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                              Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h =>
         q33)))) }) 18 q24 19 rfl rfl
       have q376 := Tropic.spot_intro q8 ({ base := 19, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q17) (Tropic.fork q8 1 (fun h => q10) fun h => Scale.v compileScale)) (Tropic.fork q8 3
                                              (fun h => q18) (Tropic.fork q8 4 (fun h => Scale.v XTR.ledgerD) fun h => Tropic.Step.cost q8 q19))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q19) (Tropic.fork q8 7 (fun h => Ej 6) fun h =>
                                              Tropic.Step.cost q8 (Ej 6))) (Tropic.fork q8 9 (fun h => q9) (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 q9) fun h => Ej 14)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12
         (fun h => Tropic.Step.cost q8 (Ej 14)) (Tropic.fork q8 13 (fun h => Ej 50) fun h => q21)) (Tropic.fork q8 15 (fun h => q22) (Tropic.fork q8 16 (fun h => Tropic.Op.mul q8 q22 q21) fun h => q23))) (Tropic.fork q8 20
         (Tropic.fork q8 18 (fun h => q24) (Tropic.fork q8 19 (fun h => Scale.v (EjS 6)) fun h => q27)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q28) fun h => q29) (Tropic.fork q8 23 (fun h => q32) fun h => q33)))) }) 19 (Scale.v
         (EjS 6)) 19 rfl rfl
       have q377 := Tropic.Mag.weak _ _ _ q13 _ _ q375 _ _ q376 (Tropic.Step.cost_ub _ _ q374) q366 (Tropic.Mag.leftMark _ _ _ _ q329)
       have q378 := Tropic.Mag.plus _ _ _ _ q377 _ (@Tropic.Mag.weak q8 _ q15 _ _ _ q376 q10 _ q34 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q8 q13 q24 _ (Tropic.Step.cost_ub _ _ q374) q366) (@Tropic.Mag.rightMark q8 q15 q14 _
         (Tropic.Mag.rootMark q8 q15)))
       have q379 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q15 _ q35) _ q378
       have q380 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 18 q24 19 rfl rfl) _ q379 (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true))
       have q381 := Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ q251 (Classical.byContradiction q348) q12 q380
       have q382 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ q15 _ q10 _ q34 q27 _ q250 (Classical.byContradiction q247) q12 q337) _ q381
       have q383 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 _ q15 _ (@Tropic.Mag.ofUnit q8 _ q15 _ (Tropic.Mag.ofOne _ _ _ q34)) 2) _ q382
       have q391 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q392 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
       have q393 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q22 _ _ _ 1 q392
       have q394 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q393 rfl
       have q395 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
       have q396 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q20 _ _ _ 1 q395
       have q397 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q396 (@Eq.refl Bool true)
       have q398 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9
         (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
         (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
       have q399 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q394 q397 q398
       have q400 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q401 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       have q402 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q400 q401
       have q403 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q9 q20) (Tropic.X.NF.atom q8 q9) (Tropic.X.NF.atom q8 q20) q402
       have q404 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q8 q22 q21)) (Tropic.X.NF.atom q8 q22) q403 q399
       have q405 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q8)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q406 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q8)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q407 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q405 q406 q300
       have q409 := Tropic.Op.subRow q8 (Tropic.Op.mul q8 q20 q22) q10
       have q410 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q20 _ _ _ 1 q158
       have q411 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q410 (@Eq.refl Bool true)
       have q412 := Tropic.X.NF.mul _ q20 _ (Tropic.Op.mul q8 q20 q22) _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q8 q20 q22)) (Tropic.X.NF.atom q8 q20) (Tropic.X.NF.atom q8 q22) q411
       have q413 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22
         (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
       have q414 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q271 q413
       have q415 := Tropic.X.NF.sub _ _ _ _ _ _ _ q409 q412 (Tropic.X.NF.one q8) q414
       have q416 := @Eq.refl (Hy ℝ) (@Tropic.Op.mul q8 (Tropic.Op.sub q8 (Tropic.Op.mul q8 q20 q22) q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))))
       have q417 := @Eq.refl (Hy ℝ) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))
       have q418 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))
       have q419 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q418 rfl
       have q420 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q8))))
       have q421 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q420 (@Eq.refl Bool true)
       have q422 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩)
         (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
       have q423 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q419 q421 q422
       have q424 := Tropic.X.NF.mul _ _ _ _ _ _ _ q416 q415 q417 q423
       have q430 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q8)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q431 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q271 q430 q300
       have q433 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9
         (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
       have q434 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q430 q433
       have q435 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩)
         (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8)))))
       have q436 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q434 q435
       have q437 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q271 q433
       have q439 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl (Tropic.X.NF.atom q8 q22) (Tropic.X.NF.atom q8 q9) q394
       have q440 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
         (Tropic.X.NF.setup q8)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q451 := fun (q1 : ¬1 / tier z 7 ≤ q5) => have q167 := (fun (q165 : @Not (@Tropic.Good q8 true false (@Tropic.Op.sub q8 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1)
         (Scale.R.val (tier z 7))) q155))) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ q5) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 _ q155) (@Tropic.Step.sign_cover q8 _ q165))) :); have q168 := (Tropic.X.D.good _ _ q29 _ _ _ q164
         (Classical.byContradiction q167) :); have q326 := (fun (q138 : ¬Tropic.Cmp q8 q13 q29 q22) => have q174 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q8 q22) q138 :); have q179 := (Tropic.X.D.plus _ _ _ _ _ _
         (Tropic.X.D.scale _ _ _ _ _ _ _ _ q174 q175) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q168 q173) q178 :); have q324 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q179 q308 q313) q320 q323 :);
         (Tropic.Step.prod_nz q8 q27 q28 q29 (@Eq.refl (Hy ℝ) q29) q143 q147 (Tropic.Step.sign_zero _ _ q154 q324) :) :); have q327 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q326)
         (Tropic.Step.prod_nz q8 q27 q28 q29 rfl q143 q147) :); have q384 := (Tropic.Mag.ofUnit _ _ q15 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofMul q8 _ q22 _ (@Tropic.spot_intro q8 _ 15 q22 19 rfl rfl) q9 _ q115 q23 _
         (@Tropic.spot_intro q8 _ 17 q23 19 rfl rfl) rfl (@Tropic.Step.prod_nz q8 q22 q9 q23 rfl q327 (Tropic.Step.cmp_z _ _ _ _ q111)))) :); have q385 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ q15 _
         (Tropic.Mag.negUnit _ _ _ q253)) _ q384 :); have q389 := (fun (q328 : Tropic.Cmp q8 q13 q23 q10) => have q386 := (Tropic.Mag.plus _ _ _ _ q385 _ (@Tropic.Mag.plus q8 _ q15 _ (@Tropic.Mag.weak q8 _ q15 q13 q29 _ q252 q22 _
         (@Tropic.spot_intro q8 _ 15 q22 19 rfl rfl) (Classical.byContradiction q326) (Tropic.Step.prod_nz q8 q27 q28 q29 rfl q143 q147) (Tropic.Mag.leftMark _ _ _ _ q329)) _ (@Tropic.Mag.weak q8 _ q15 q13 q23 _
         (@Tropic.spot_intro q8 _ 17 q23 19 rfl rfl) q10 _ q34 q328 (@Tropic.Step.prod_nz q8 q22 q9 q23 rfl q327 (Tropic.Step.cmp_z _ _ _ _ q111)) (Tropic.Mag.leftMark _ _ _ _ q329))) :);
         have q387 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q115 q111 q12 _ (Tropic.Mag.plus _ _ _ _ q383 _ q386) (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true)) :); have q388 := (Tropic.Mag.joinOut _ _ _ _
         (Tropic.Mag.joinOut _ _ _ _ q343 q345) q387 :); (Tropic.Mag.finish _ _ q388 :) :); have q390 := (Tropic.X.D.small _ false _ true q10 _ (Tropic.X.NF.one q8) q389 :); have q428 := (fun (q425 : Tropic.Good q8 false false q20) =>
         have q426 := (Iff.mpr (Tropic.Step.inv_good q8 q20 q22 rfl false false) q425 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q326) (Tropic.Step.prod_nz q8 q27 q28 q29 rfl q143 q147) q426 :) :);
         have q429 := (Tropic.X.clearEq _ _ q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q8))) rfl q428 :); have q432 := (Tropic.X.D.negate _ _ _ _ _
         (Tropic.X.D.good _ false q23 true _ _ q424 q429) q431 :); have q442 := (fun (q137 : ¬Tropic.Cmp q8 q13 q23 (Tropic.Op.mul q8 q22 q21)) => have q408 := (Tropic.X.D.negate _ _ _ _ _
         (Tropic.X.D.small _ false _ true _ _ q404 q137) q407 :); have q438 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q390 q391) (Tropic.X.D.plus _ _ _ _ _ _ q408 q432 q436) q437 :); (Tropic.Step.prod_nz _ _ _ _ rfl q327
         (Tropic.Step.cmp_z _ _ _ _ q111) (Tropic.X.D.doneNeg _ _ _ _ _ q438 q439 q440) :) :); have q443 := (Tropic.Step.prod_nz _ _ _ _ rfl q327 (Tropic.Step.cmp_z _ _ _ _ q111) :); have q445 := (fun
         (q136 : Tropic.Good q8 false false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q442) q443 (@Tropic.Step.prod_right q8 q22 q21 _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q8 q22 q21)) q136) :);
         have q446 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q8 _ q16 _ q10 _ q34 q9 _ q115 q111 q12) _ (@Tropic.Mag.ofUnit q8 _ q16 _ (@Tropic.Mag.ofMul q8 _ q22 _ (@Tropic.spot_intro q8 _ 15 q22 19 rfl rfl) q21 _
         (@Tropic.spot_intro q8 _ 14 q21 19 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 16 _ 19 (@Eq.refl (Hy ℝ) (Tropic.Op.mul q8 q22 q21)) rfl) (@Eq.refl (Hy ℝ) (Tropic.Op.mul q8 q22 q21)) (@Tropic.Step.cmp_link q8 q13 q23 _
         (Classical.byContradiction q442) q443))) :); have q447 := (Tropic.Mag.ofUnit _ _ q16 _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofMul q8 _ q22 _ (@Tropic.spot_intro q8 _ 15 q22 19 rfl rfl) q9 _ q115 q23 _
         (@Tropic.spot_intro q8 _ 17 q23 19 rfl rfl) rfl q443)) :); have q448 := (Tropic.Mag.plus _ _ _ _ q447 _ (@Tropic.Mag.weak q8 _ q16 q13 q23 _ (@Tropic.spot_intro q8 _ 17 q23 19 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 16 _ 19 (@Eq.refl
         (Hy ℝ) (Tropic.Op.mul q8 q22 q21)) rfl) (Classical.byContradiction q442) q443 q54) :); have q449 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 14 q21 19 rfl rfl) _ _ q34 q135 q445 _
         (Tropic.Mag.plus _ _ _ _ q446 _ q448) (@Tropic.checked q8 _ _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q130 q449) :)
       exact Classical.byContradiction q451)
    · rw [Sector.through_dim]
      exact lx.cash hx lt
