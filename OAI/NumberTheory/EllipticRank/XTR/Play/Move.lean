-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Deck
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Cost
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
namespace Deck
variable {L : ℝˢ} {c : Cable E (peak G) D (peak H) L}
variable {d : Deck E} {e : Deck D}

def Wed (d : Deck E) (c : Cable E (peak G) D (peak H) L) (e : Deck D) :=
  ∀ t, c.Wire (d.tok t) (e.tok t)

/-- Token wires sufficient to build deck. -/
theorem send {Y : Tok → D.Ray} (l : Legal Y)
    (h : ∀ t, c.Wire (d.tok t) (Y t)) :
    ∃ e : Deck D, e.tok = Y ∧ d.Wed c e :=
  ⟨⟨c.bay d.bay,Y,l,fun _ _ => Cable.Twin.out ⟨d.wave ..,h _,h _⟩⟩,rfl,h⟩

theorem Wed.duo (h : d.Wed c e) (t) :
    c.Twin d.bay (d.tok t) (d.tok (twin t)) (e.tok t) (e.tok (twin t)) :=
  ⟨d.duo t,h t,h _⟩

theorem Wed.path (h : d.Wed c e) (b q s j) :
    c.Twin d.bay (d.path b q s j) (d.path b q (rev s) j)
      (e.path b q s j) (e.path b q (rev s) j) :=
  ⟨d.path_wave ..,h _,h _⟩

theorem Wed.atom (h : d.Wed c e) (b q s i) :
    c.Twin d.bay (d.atom b q s i) (d.atom b q (rev s) i)
      (e.atom b q s i) (e.atom b q (rev s) i) :=
  ⟨d.atom_wave ..,(h _).bend rfl (dial_tame _ _) (dial_whole _ _),
    (h _).bend rfl (dial_tame _ _) (dial_whole _ _)⟩

/-- Program running sums persist: each step equation transmitted. -/
theorem Wed.plays (h : d.Wed c e) (p : d.Plays) : e.Plays where
  zero b q s := (h.path ..).eq .zero (p.zero b q s)
  step b q s i := ((h.path ..).add (h.atom ..) (h.path ..) (p.step b q s i).symm).symm

/-- Bound bent energies and also squared distances between tokens. -/
structure Expense (d : Deck E) (e : Deck D) (L : ℝˢ) : Prop where
  mild : polish.Mod L
  nn : 0 ≤ L
  energy (t) {f : Curve G} {g : Curve H} (eq : f.run = g.run) (m : f.Tame (peak G)) :
    ((e.tok t).bend g).energy.val ≤ₐ[polish.v] L * ((d.tok t).bend f).energy.val
  d2 (t u) : ((e.tok t).d2 (e.tok u)).val ≤ₐ[polish.v] L * ((d.tok t).d2 (d.tok u)).val

theorem Wed.expense (h : d.Wed c e)
    (dist : ∀ t u, ((e.tok t).d2 (e.tok u)).val ≤ₐ[(peak G).val]
      L * ((d.tok t).d2 (d.tok u)).val) :
    d.Expense e L where
  mild := by (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1 _
              let q2 := Scale.v polish
              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
              let q6 := Tropic.Step.one q5
              have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
              have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
              have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
              let q11 := Scale.R.val (Scale.res G q2)
              let q12 := q2 - q11
              let q13 := Tropic.Step.cost q5 q11
              have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              let q15 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q12) fun h => q6) (Tropic.fork q5 2 (fun h => q13) fun h => q11)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
                q2) fun h => Tropic.Step.cost q5 q2) (Tropic.fork q5 6 (fun h => L) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2 q2))) }
              have q16 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q15 7 2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
              have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q15 8 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 7 2 11 rfl rfl) (Tropic.Op.subRow q5 2 q2)
              have q18 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
              have q20 := Tropic.spot_intro q5 q15 8 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
              have q21 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 509000000))
              have q24 := fun (q10 : ¬Tropic.Promo q5 true q6 q2) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q2 11 rfl rfl) q10 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 11 4))) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q20 q21) :);
                (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1)
                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q22) 1
                   (@Tropic.checked q5 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
              have q25 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
              let q26 := Tropic.Step.two q5
              have q27 := Tropic.spot_intro q5 q15 5 (Tropic.Step.cost q5 q2) 11 rfl rfl
              have q28 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q2)
              have q29 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q15 4 q2 11 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_link _ q26 _ _ q25 q9) q28
              have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q2 _ (@Tropic.spot_intro q5 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q2 (@Tropic.Mag.rootMark q5 _))) _ q29
              have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl))) _ q30
              have q33 := @Cable.budget G κ C H μ B E (peak G) D (peak H) L c
              have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl)
              have q36 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q35)
              have q39 := fun (q37 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q37)
              have q56 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q12 _ (@Tropic.spot_intro q5 q15 0 q12 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 3 q11 11 rfl rfl) q2 _
                (Tropic.spot_intro q5 q15 4 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q11)))
              have q70 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q35)
              have q71 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q15 2 q13 11 rfl rfl)
              have q74 := fun (q1 : ¬Scale.Mod polish L) => have q44 := (fun (q34 : Tropic.Cmp q5 q26 q13 q6) => have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q13 11 rfl rfl) _ _
                (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) q34 q39 (Tropic.Mag.twoMark q5 q2) :); have q41 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q13 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q40)
                (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 L 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) (And.right q33)
                (Tropic.Step.cmp_z q5 q2 L q6 q1) q41 :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 L 11 rfl rfl) q1 q9 _ q42
                (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q5 q15 2 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q11 11 rfl rfl)
                (Tropic.Step.cost_ub _ _ q44) q39 q28 :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.weak q5 q15 _ _ q11 _ (Tropic.spot_intro q5 q15 3 q11 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl)
                (@Scale.R.mod G _) (@Tropic.Step.cmp_link q5 q26 q13 q11 (Tropic.Step.cost_ub _ _ q44) q39) (@Tropic.Mag.leftMark q5 _ _ q2 (@Tropic.Mag.rootMark q5 _))) :); have q47 := (Tropic.Mag.plus _ _ _ _
                (@Tropic.Mag.ofUnit q5 q15 _ _ (@Tropic.Mag.negUnit q5 q15 _ (@Tropic.Mag.ofOne q5 q15 _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl)))) _ q46 :); have q48 := (Tropic.Mag.forceMark _ _ _ _ _
                (Tropic.spot_intro q5 q15 2 q13 11 rfl rfl) _ q47 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 L 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl)
                (And.right q33) (Tropic.Step.cmp_z q5 q2 L q6 q1) q48 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 L 11 rfl rfl) q1 q9 _ q49
                (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q52 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _
                (@Tropic.spot_intro q5 _ 4 q2 11 rfl rfl) q3 q9 _ q31 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q50) :) :); have q53 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                (Classical.byContradiction q52) :); have q54 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q12) (@Iff.refl _) q53 :); have q62 := (fun (q57 : Tropic.Cmp q5 q26 q11 q2) => have q58 := (Tropic.Mag.plus _ _ _ _
                (@Tropic.Mag.plus q5 q15 q2 _ (@Tropic.Mag.marked q5 q15 q2 q2 _ q27 (@Tropic.Mag.rootMark q5 q2)) _ (@Tropic.Mag.weak q5 q15 q2 q26 q2 _ (Tropic.spot_intro q5 q15 4 q2 11 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q5 q2)
                (Tropic.Step.cmp_link _ q26 _ _ q25 q9) (Tropic.Mag.twoMark q5 q2))) _ (@Tropic.Mag.plus q5 q15 q2 _ (@Tropic.Mag.weak q5 q15 q2 q26 q13 _ (Tropic.spot_intro q5 q15 2 q13 11 rfl rfl) q11 _
                (Tropic.spot_intro q5 q15 3 q11 11 rfl rfl) (Tropic.Step.cost_ub _ _ q44) q39 (Tropic.Mag.twoMark q5 q2)) _ (@Tropic.Mag.weak q5 q15 q2 q26 q11 _ (Tropic.spot_intro q5 q15 3 q11 11 rfl rfl) q2 _
                (Tropic.spot_intro q5 q15 4 q2 11 rfl rfl) q57 (@Tropic.Step.cmp_link q5 q26 q13 q11 (Tropic.Step.cost_ub _ _ q44) q39) (Tropic.Mag.twoMark q5 q2))) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _
                (Tropic.spot_intro q5 q15 2 q13 11 rfl rfl) _ q58 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 6 L 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl)
                (And.right q33) (Tropic.Step.cmp_z q5 q2 L q6 q1) q59 :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 6 L 11 rfl rfl) q1 q9 _ q60
                (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 4 q2 11 rfl rfl) q62 :); have q66 := (Tropic.Step.cmp_link _ q26 _ _
                (Tropic.Step.cost_ub _ _ q44) q39 :); have q68 := (fun (q55 : ¬Tropic.Cmp q5 q26 q11 q12) => have q64 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q15 0 q12 11 rfl rfl) q55 :);
                have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q63 (Tropic.Pack.spot (Nat.pow 11 0)) q64 :); (Tropic.Lin.finish q5 q15 false q11 true (Tropic.Pack.spot (Nat.pow 11 3))
                (Tropic.spot_intro q5 q15 3 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q65) 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) q66 :) :);
                have q69 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68) q66 :); have q72 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q70 _ q71) _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q26 q13 _
                (Tropic.spot_intro q5 q15 2 q13 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 3 q11 11 rfl rfl) (Tropic.Step.cost_ub _ _ q44) q39 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q15 _ q26 q11 _
                (Tropic.spot_intro q5 q15 3 q11 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 0 q12 11 rfl rfl) (Classical.byContradiction q68) q66 (@Tropic.Mag.twoMark q5 _))) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _
                (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q54 q69 _ q72 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :)
              exact Classical.byContradiction q74)
  nn := by (set_option backward.isDefEq.respectTransparency false in
            have q2 := @Cable.budget G κ C H μ B E (peak G) D (peak H) L c
            exact Classical.byContradiction (fun (q1 : ¬0 ≤ L) => q1 (And.left q2)))
  energy t _ _ eq m := by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 qi2 qi3 qi4
                           let q2 := Scale.v polish
                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                           let q6 := Tropic.Step.one q5
                           have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                           have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
                           have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                           let q10 := Scale.R.val (Scale.res G q2)
                           let q11 := q2 - q10
                           let q12 := Tropic.Step.cost q5 q2
                           have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q6) (Tropic.fork q5 2 (fun h => q12) (Tropic.fork q5 3 (fun h => q2) fun h =>
                                                              Q 510000000))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => max (Scale.R.val (Ray.energy (Ray.bend (e.tok t) qi4)) - L * Scale.R.val (Ray.energy (Ray.bend (d.tok t) qi3))) 0)
                             fun h => 2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 2 q2) (Tropic.fork q5 8 (fun h => q10) fun h => Tropic.Step.cost q5 q10))) }
                           have q15 := Tropic.spot_intro q5 q14 4 (Q 510000000) 11 rfl rfl
                           have q16 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                           have q17 := Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rightMark _ _ _ _ q16)
                           have q18 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
                           have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) _ _ q15 q8 q9 _ q17 q18
                           let q21 := Tropic.Step.two q5
                           have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl)
                           have q26 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q25)
                           have q29 := fun (q27 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q27)
                           have q35 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                           have q38 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 6 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) 1 2
                             (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 7 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 6 _ 11 rfl rfl)
                             (@Tropic.Op.subRow q5 _ q2)))
                           have q40 := Tropic.spot_intro q5 q14 7 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
                           have q41 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 509000000))
                           have q44 := fun (q37 : ¬Tropic.Promo q5 true q6 q2) => have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl) q37 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                             (Tropic.Pack.spot (Nat.pow 11 3))) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q40 q41) :);
                             (Tropic.Lin.finish q5 q14 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
                                (Tropic.Lin.plus _ _ _ _ _ q38 _ q42) 1 (@Tropic.checked q5 q14 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                           have q45 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44)
                           have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q21 _ _ q45 q9)
                             (@Tropic.Mag.leftMark q5 _ _ _ q16)
                           have q70 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q44)
                           have q75 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q25)
                           have q76 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl)
                           have q79 := fun (q1 : ¬AlmostLE q2 (Scale.R.val (Ray.energy (Ray.bend (e.tok t) qi4))) (L * Scale.R.val (Ray.energy (Ray.bend (d.tok t) qi3)))) => have q23 := (fun (q22 : ¬Tropic.Cmp q5 q2 q6 (max (Scale.R.val
                             (Ray.energy (Ray.bend (e.tok t) qi4)) - L * Scale.R.val (Ray.energy (Ray.bend (d.tok t) qi3))) 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q24 := (Tropic.Step.cmp_link _ _ _ _
                             (Classical.byContradiction q23) q9 :); have q34 := (fun (q20 : Tropic.Cmp q5 q21 q12 q6) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ _
                             (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) q20 q29 (Tropic.Mag.twoMark q5 q10) :); have q31 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q26 _ q30)
                             (@Tropic.checked q5 q14 _ 11 rfl rfl) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 5 _ 11 rfl rfl)
                             (Classical.byContradiction q23) q9 q31 :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q14 5 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                             (@Cable.Twin.energy G κ C E H μ B D _ _ L _ c _ _ _ _ qi3 qi4 (@duo G qi1 κ C E H qi2 μ B D L c d e h t) eq m)) q24 _ q32 (@Tropic.checked q5 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q33 :) :);
                             have q36 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q34) q29 q35 :);
                             have q47 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q14 _ _ (@Tropic.Mag.negUnit q5 q14 _ (@Tropic.Mag.ofOne q5 q14 _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl)))) _
                             (Tropic.Mag.plus _ _ _ _ q36 _ q46) :); have q48 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ q47 (@Tropic.checked q5 q14 _ 11 rfl rfl) :);
                             have q49 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q48 :); have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q5 q14 _ q21 q2 _
                             (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl) q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) (@Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_link _ q21 _ _ q45 q9) q35) :); have q51 := (Tropic.Mag.plus _ _ _ _
                             (@Tropic.Mag.ofUnit q5 q14 _ _ (@Tropic.Mag.ofOne q5 q14 _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl))) _ q50 :); have q54 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) =>
                             have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl) q3 q9 _ q51 (@Tropic.checked q5 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                             (Tropic.Mag.joinOut _ _ _ _ q19 q52) :) :); have q55 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q54) :); have q56 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q11)
                             (@Iff.refl _) q55 :); have q65 := (fun (q58 : Tropic.Promo q5 true q2 q10) => have q59 := (Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 8 q10 11 rfl rfl)
                             (Tropic.Step.promo_cmp _ _ _ _ q58) (Tropic.Step.cmp_link _ q21 _ _ q45 q9) (Tropic.Mag.twoMark q5 q10) :); have q60 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q14 q10 q21 q10 _
                             (Tropic.spot_intro q5 q14 8 q10 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 9 _ 11 rfl rfl) (@Tropic.Step.cost_lb q5 q10) (@Tropic.Step.cmp_link q5 q21 q2 q10 (@Tropic.Step.promo_cmp q5 q2 q10 _ q58)
                             (Tropic.Step.cmp_link _ q21 _ _ q45 q9)) (Tropic.Mag.twoMark q5 q10)) _ q59 :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q14 q10 _ (@Tropic.Mag.weak q5 q14 q10 q21 q12 _
                             (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q34) q29 (Tropic.Mag.twoMark q5 q10)) _ (@Tropic.Mag.marked q5 q14 q10 q10 _
                             (@Tropic.spot_intro q5 q14 9 _ 11 rfl rfl) (@Tropic.Mag.rootMark q5 q10))) _ q60 :); have q62 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) _ q61
                             (@Tropic.checked q5 q14 _ 11 rfl rfl) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 5 _ 11 rfl rfl)
                             (Classical.byContradiction q23) q9 q62 :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q14 5 _ 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                             (@Cable.Twin.energy G κ C E H μ B D _ _ L _ c _ _ _ _ qi3 qi4 (@duo G qi1 κ C E H qi2 μ B D L c d e h t) eq m)) q24 _ q63 (@Tropic.checked q5 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :);
                             have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 8 q10 11 rfl rfl) q65 :); have q72 := (fun (q57 : ¬Tropic.Promo q5 true q2 q11) => have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                             (Tropic.spot_intro q5 q14 0 q11 11 rfl rfl) q57 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q67 :);
                             have q69 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q2 _ (@Tropic.Lin.radd q5 q14 q11 _ (@Tropic.spot_intro q5 q14 0 q11 11 rfl rfl) q10 _ (@Tropic.spot_intro q5 q14 8 q10 11 rfl rfl) q2 _
                             (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q10))) _ q68 :); (Tropic.Lin.finish q5 q14 true q2 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl)
                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q69 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q70 :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _
                             (Classical.byContradiction q72) :); have q74 := (Tropic.Step.cmp_link _ q21 _ _ q73 (Tropic.Step.cmp_link _ q21 _ _ q45 q9) :); have q77 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q75 _ q76) _
                             (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ q21 q12 _ (Tropic.spot_intro q5 q14 2 q12 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q34) q29
                             (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q14 _ q21 q2 _ (Tropic.spot_intro q5 q14 3 q2 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q14 0 q11 11 rfl rfl) q73 (Tropic.Step.cmp_link _ q21 _ _ q45 q9)
                             (@Tropic.Mag.twoMark q5 _))) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q56 q74 _ q77
                             (@Tropic.checked q5 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :)
                           exact Classical.byContradiction q79)
  d2 t u := by (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2
                let q2 := Scale.v polish
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                let q6 := Tropic.Step.one q5
                have q7 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q7)
                have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q6 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                let q10 := Scale.R.val (Scale.res G q2)
                let q11 := q2 - q10
                let q12 := Tropic.Step.cost q5 q2
                let q13 := max (Scale.R.val (Ray.d2 (e.tok t) (e.tok u)) - L * Scale.R.val (Ray.d2 (d.tok t) (d.tok u))) 0
                have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                let q15 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q11) fun h => q6) (Tropic.fork q5 2 (fun h => q12) (Tropic.fork q5 3 (fun h => q2) fun h => Q 510000000)))
                                                   (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => q13) fun h => 2) (Tropic.fork q5 7 (fun h => Tropic.Op.sub q5 2 q2) (Tropic.fork q5 8 (fun h => q10) fun h => Tropic.Step.cost q5 q10))) }
                have q16 := Tropic.spot_intro q5 q15 4 (Q 510000000) 11 rfl rfl
                have q17 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                have q18 := Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rightMark _ _ _ _ q17)
                have q19 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
                have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ q16 q8 q9 _ q18 q19
                let q22 := Tropic.Step.two q5
                have q23 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q6 q13) (@Iff.refl _) (dist t u)
                have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl)
                have q28 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q27)
                have q31 := fun (q29 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q29)
                have q37 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                have q40 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q15 _ (@Tropic.Lin.rscale q5 q15 _ _ (@Tropic.spot_intro q5 q15 6 _ 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) 1 2
                  (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 7 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 6 _ 11 rfl rfl)
                  (@Tropic.Op.subRow q5 _ q2)))
                have q42 := Tropic.spot_intro q5 q15 7 (Tropic.Op.sub q5 2 q2) 11 rfl rfl
                have q43 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 q2)) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 509000000))
                have q46 := fun (q39 : ¬Tropic.Promo q5 true q6 q2) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) q39 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 11 3))) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q42 q43) :);
                  (Tropic.Lin.finish q5 q15 true q6 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                     (Nat.pow 11 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                     (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q44) 1
                     (@Tropic.checked q5 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                have q48 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q22 _ _ q47 q9)
                  (@Tropic.Mag.leftMark q5 _ _ _ q17)
                have q72 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q46)
                have q77 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q27)
                have q78 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl)
                have q81 := fun (q1 : ¬AlmostLE q2 (Scale.R.val (Ray.d2 (e.tok t) (e.tok u))) (L * Scale.R.val (Ray.d2 (d.tok t) (d.tok u)))) => have q25 := (fun (q24 : ¬Tropic.Cmp q5 q2 q6 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :);
                  have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q25) q9 :); have q36 := (fun (q21 : Tropic.Cmp q5 q22 q12 q6) => have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) _ _
                  (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) q21 q31 (Tropic.Mag.twoMark q5 q10) :); have q33 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q28 _ q32)
                  (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 q13 11 rfl rfl) (Classical.byContradiction q25) q9 q33 :);
                  have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) q23 q26 _ q34 (@Tropic.checked q5 q15 _ 11 rfl rfl) :);
                  (Tropic.Mag.finish _ _ q35 :) :); have q38 := (Tropic.Mag.weak _ _ _ q22 _ _ (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q36) q31 q37 :);
                  have q49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ (@Tropic.Mag.negUnit q5 q15 _ (@Tropic.Mag.ofOne q5 q15 _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q38 _ q48) :);
                  have q50 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) _ q49 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q51 := (Tropic.Mag.marked _ _ _ _ _
                  (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) q50 :); have q52 := (Tropic.Mag.plus _ _ _ _ q51 _ (@Tropic.Mag.weak q5 q15 _ q22 q2 _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) q12 _
                  (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) (@Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_link _ q22 _ _ q47 q9) q37) :); have q53 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q15 _ _ (@Tropic.Mag.ofOne q5 q15 _
                  (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl))) _ q52 :); have q56 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _
                  (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) q3 q9 _ q53 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q54) :) :); have q57 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2)
                  (Classical.byContradiction q56) :); have q58 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q11) (@Iff.refl _) q57 :); have q67 := (fun (q60 : Tropic.Promo q5 true q2 q10) => have q61 := (Tropic.Mag.weak _ _ _ q22 _ _
                  (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q15 8 q10 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q60) (Tropic.Step.cmp_link _ q22 _ _ q47 q9) (Tropic.Mag.twoMark q5 q10) :);
                  have q62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q15 q10 q22 q10 _ (Tropic.spot_intro q5 q15 8 q10 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 9 _ 11 rfl rfl) (@Tropic.Step.cost_lb q5 q10)
                  (@Tropic.Step.cmp_link q5 q22 q2 q10 (@Tropic.Step.promo_cmp q5 q2 q10 _ q60) (Tropic.Step.cmp_link _ q22 _ _ q47 q9)) (Tropic.Mag.twoMark q5 q10)) _ q61 :); have q63 := (Tropic.Mag.plus _ _ _ _
                  (@Tropic.Mag.plus q5 q15 q10 _ (@Tropic.Mag.weak q5 q15 q10 q22 q12 _ (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q36) q31
                  (Tropic.Mag.twoMark q5 q10)) _ (@Tropic.Mag.marked q5 q15 q10 q10 _ (@Tropic.spot_intro q5 q15 9 _ 11 rfl rfl) (@Tropic.Mag.rootMark q5 q10))) _ q62 :); have q64 := (Tropic.Mag.forceMark _ _ _ _ _
                  (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) _ q63 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) _ _
                  (Tropic.spot_intro q5 q15 5 q13 11 rfl rfl) (Classical.byContradiction q25) q9 q64 :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 q13 11 rfl rfl) _ _
                  (Tropic.spot_intro q5 q15 1 q6 11 rfl rfl) q23 q26 _ q65 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :); have q68 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                  (Tropic.spot_intro q5 q15 8 q10 11 rfl rfl) q67 :); have q74 := (fun (q59 : ¬Tropic.Promo q5 true q2 q11) => have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q11 11 rfl rfl) q59 :);
                  have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _
                  (@Tropic.Lin.ofZero q5 q15 _ q2 _ (@Tropic.Lin.radd q5 q15 q11 _ (@Tropic.spot_intro q5 q15 0 q11 11 rfl rfl) q10 _ (@Tropic.spot_intro q5 q15 8 q10 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl)
                  (@Tropic.Op.subRow q5 q2 q10))) _ q70 :); (Tropic.Lin.finish q5 q15 true q2 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 11 0))))) q71 0 (@Tropic.checked q5 q15 _ 11 rfl rfl) q72 :) :); have q75 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74) :); have q76 := (Tropic.Step.cmp_link _ q22 _ _ q75
                  (Tropic.Step.cmp_link _ q22 _ _ q47 q9) :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q22 q12 _
                  (Tropic.spot_intro q5 q15 2 q12 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) (Tropic.Step.cost_ub _ _ q36) q31 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q15 _ q22 q2 _
                  (Tropic.spot_intro q5 q15 3 q2 11 rfl rfl) q11 _ (Tropic.spot_intro q5 q15 0 q11 11 rfl rfl) q75 (Tropic.Step.cmp_link _ q22 _ _ q47 q9) (@Tropic.Mag.twoMark q5 _))) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q58 q76 _ q79 (@Tropic.checked q5 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :)
                exact Classical.byContradiction q81)

theorem Expense.trans {E' : Lab C} {d' : Deck E'} {M : ℝˢ}
    (h : d.Expense d' M) (k : d'.Expense e L) : d.Expense e (L*M) where
  mild := by (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1 qi2
              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
              let q5 := Q 509000000
              have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
              let q8 := Tropic.Step.one q4
              have q9 := Tropic.Step.cmp_link q4 (Scale.v polish) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
              have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => L * M) (Tropic.fork q4 2 (fun h => L) fun h => M) }) 0 q8 11 rfl rfl
              have q11 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q10)
              have q22 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => L * M) (Tropic.fork q4 2 (fun h => L) fun h => M) }) 1 (L * M) 11 rfl rfl
              have q23 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q8) fun h => L * M) (Tropic.fork q4 2 (fun h => L) fun h => M) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
              have q25 := fun (q1 : ¬Scale.Mod polish (L * M)) => have q12 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v polish) _ q11) _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofMul q4 _ L _
                (@Tropic.spot_intro q4 _ 2 L 11 rfl rfl) M _ (@Tropic.spot_intro q4 _ 3 M 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 _ 11 rfl rfl) rfl (@Tropic.Step.cmp_z q4 _ _ q8 q1))) :); have q15 := (fun
                (q13 : Tropic.Good q4 false false M) => Tropic.Step.cmp_z q4 (Scale.v polish) (L * M) q8 q1 (Tropic.Step.prod_right q4 L M (L * M) rfl q13) :); have q16 := (Tropic.Mag.weak _ _ _ _ _ _
                (@Tropic.spot_intro q4 _ 3 M 11 rfl rfl) _ _ q10 (@mild _ qi1 _ _ _ _ qi1 _ _ _ _ _ _ h) q15 (Tropic.Mag.rootMark q4 (Scale.v polish)) :); have q19 := (fun (q17 : Tropic.Good q4 false false L) => Tropic.Step.cmp_z q4
                (Scale.v polish) (L * M) q8 q1 (Tropic.Step.prod_left q4 L M (L * M) rfl q17) :); have q20 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 L 11 rfl rfl) _ _ q10 (@mild _ qi1 _ _ _ _ qi2 _ _ _ _ _ _ k) q19
                (Tropic.Mag.rootMark q4 (Scale.v polish)) :); have q21 := (Tropic.Mag.plus _ _ _ _ q12 _ (Tropic.Mag.plus _ _ _ _ q16 _ q20) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q22 q1 q9 _ q21 q23 :);
                (Tropic.Mag.finish _ _ q24 :)
              exact Classical.byContradiction q25)
  nn := mul_nonneg k.nn h.nn
  energy t _ _ eq m := by
    rw [mul_assoc]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q2 := Scale.R.val (Ray.energy (Ray.bend (e.tok t) qi4))
     let q3 := Scale.R.val (Ray.energy (Ray.bend (d.tok t) qi3))
     let q4 := M * q3
     let q5 := L * q4
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Scale.R.val (Ray.energy (Ray.bend (d'.tok t) qi3))
     let q10 := q9 - M * q3
     let q11 := max q10 0
     let q13 := Tropic.Step.two q8
     let q14 := q2 - q5
     let q15 := max q14 0
     let q16 := Tropic.Op.mul q8 L q11
     let q18 := Tropic.Op.sub q8 q15 (Tropic.Step.zero q8)
     let q20 := Tropic.Step.one q8
     have q22 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q23 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 509000000) (Q 510000000) q20) (@Iff.refl _) (Q_gap q22)
     have q24 := Tropic.Step.cmp_link q8 (Scale.v G) (Q 510000000) q20 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q23)
     have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q8)
     have q26 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q27 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)) _ (Tropic.Op.subRow q8 q15 (Tropic.Step.zero q8)) (Tropic.X.NF.atom q8 q15) q25 q26
     let q32 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
     let q33 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) M (nat_lit 1) q32
     let q34 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q33
     have q35 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q32
     have q36 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) M _ _ _ 1 q35
     have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
     have q38 := Tropic.X.NF.mul q8 M q3 q4 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) M (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q32) q34 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4) (Tropic.X.NF.atom q8 M) (Tropic.X.NF.atom q8 q3) q37
     let q39 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))
     have q40 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q33
     have q41 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) L _ _ _ 1 q40
     have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
     have q43 := Tropic.X.NF.mul q8 L q4 q5 q39 q34 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33)) (@Eq.refl (NSA.Obj.El
       (fixed ℝ)) q5) (Tropic.X.NF.atom q8 L) q38 q42
     have q44 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q45 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q46 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q44 q45
     have q47 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q5) (Tropic.X.NF.atom q8 q2) q43 q46
     have q48 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
     have q49 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q49 q50 q48
     have q52 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q53 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q51 q52
     have q54 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q15 q14) (Tropic.X.NF.atom q8 q15) q47 q53
     have q60 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q51 q60 q48
     let q64 := L * q9
     let q65 := max (q2 - q64) 0
     have q66 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h =>
       q65)) }) 5 q65 13 rfl rfl
     have q67 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h =>
       q65)) }) 1 q20 13 rfl rfl
     have q68 := @energy _ qi1 _ _ _ _ qi2 _ _ _ _ _ _ k t _ _ eq m
     have q69 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v polish) q20 q65) (@Iff.refl _) q68
     have q71 := Tropic.checked q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h => q65)) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
     have q75 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q76 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q77 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q8) q65 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q78 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q76 q77
     let q80 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
     have q81 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q80
     have q82 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) L _ _ _ 1 q81
     have q83 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
     have q84 := Tropic.X.NF.mul q8 L q9 q64 q39 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q80) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q80)) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q64) (Tropic.X.NF.atom q8 L) (Tropic.X.NF.atom q8 q9) q83
     have q85 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q80) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q86 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q85 q45
     have q87 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q64) (Tropic.X.NF.atom q8 q2) q84 q86
     have q88 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q80) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q89 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q88 q50 q48
     have q90 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q91 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q89 q90
     have q92 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q65 (q2 - q64)) (Tropic.X.NF.atom q8 q65) q87 q91
     have q93 := Tropic.X.D.good _ true q15 false _ _ q92 (@Tropic.Op.maxX q8 _ _)
     have q94 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q95 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q80)
     have q96 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q94 q95
     have q97 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q9 q4) (Tropic.X.NF.atom q8 q9) q38 q96
     have q98 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q99 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q100 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
     have q101 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q100)
     have q102 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q99 q101
     have q103 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q98 q102 q101
     have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q11 q10) (Tropic.X.NF.atom q8 q11) q97 q103
     have q105 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q82 rfl
     have q106 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q100
     have q107 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) L _ _ _ 1 q106
     have q108 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q107 rfl
     have q109 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q80))
       (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q100))
     have q110 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q105 q108 q109
     have q111 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33))
       (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q100))
       (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q80)))
     have q112 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q42 q110 q111
     have q113 := Tropic.X.NF.mul _ L _ (Tropic.Op.mul q8 L (Tropic.Op.sub q8 q11 q10)) _ _ _ rfl (Tropic.X.NF.atom q8 L) q104 q112
     have q114 := Tropic.Step.prod_sign q8 L (Tropic.Op.sub q8 q11 q10) (Tropic.Op.mul q8 L (Tropic.Op.sub q8 q11 q10)) rfl false false (@nn _ qi1 _ _ _ _ qi2 _ _ _ _ _ _ k) (Tropic.Op.maxX q8 q10 (Tropic.Step.zero q8))
     have q116 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q100) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q117 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q80))
     have q118 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q116 q117
     have q119 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33))
       (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q80))
     have q120 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q118 q119
     have q122 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q123 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q88 q122
     have q124 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33))
       (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q125 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q123 q124
     have q126 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q127 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q125 q126
     have q128 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q44 q128 q48
     have q130 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q131 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q129 q130 q48
     have q132 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q133 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q131 q132
     have q135 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q150 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h =>
       q65)) }) 3 L 13 rfl rfl
     have q151 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h =>
       q65)) }) 0 q11 13 rfl rfl
     have q152 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h =>
       q65)) }) 4 q16 13 rfl rfl
     have q157 := @rfl (NSA.Obj.El (fixed ℝ) → NSA.Obj.El (fixed ℝ)) qi3.run
     have q158 := @energy _ qi1 _ _ _ _ qi1 _ _ _ _ _ _ h t _ _ q157 m
     have q159 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v polish) q20 q11) (@Iff.refl _) q158
     have q160 := Tropic.checked q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h => q65)) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
     have q162 := fun (q1 : ¬AlmostLE (Scale.v polish) q2 q5) => have q21 := (fun (q19 : ¬Tropic.Cmp q8 (Scale.v polish) q20 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q30 := (fun (q17 : ¬Tropic.Cmp q8 q13 q15 q18) =>
       have q28 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q27 q17) (Tropic.X.NF.atom q8 q15) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 q28 :) :);
       have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 :); have q58 := (fun (q55 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q15 q14)) => have q56 := (Tropic.Op.maxComp q8 q14 (Tropic.Step.zero q8) q55 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q31 q56 :) :); have q59 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q58) :); have q62 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.good _ _ q15 _ _ _ q54 q59) q61 :); have q73 := (fun (q63 : Tropic.Cmp q8 q13 q15 q65) => have q70 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ _ _ q20 _ q67 q15 _ (@Tropic.spot_intro q8 _ 2 q15 13 rfl rfl)
       (Classical.byContradiction q21) q24 (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 _ _ q13 q15 _ (@Tropic.spot_intro q8 _ 2 q15 13 rfl rfl) q65 _ q66 q63 q31 (@Tropic.Mag.twoMark q8 _)) :);
       have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ q67 q69 (Tropic.Step.cmp_link _ _ _ _ q63 q31) _ q70 q71 :); (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.X.D.small q8 true q15 true q65 (@Cash.Proof.leaf (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Tropic.X.NF.atom q8 _) q73 :);
       have q79 := (Tropic.X.D.plus _ _ _ _ _ _ q62 (Tropic.X.D.negate _ _ _ _ _ q74 q75) q78 :); have q141 := (fun (q12 : ¬Tropic.Cmp q8 q13 q15 q16) => have q115 := (Tropic.X.D.small _ true _ true _ _
       (@Tropic.X.NF.mul q8 L q11 q16 q39 _ _ rfl (Tropic.X.NF.atom q8 L) (Tropic.X.NF.atom q8 q11) q108) q12 :); have q121 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q15 false _ _ q113 q114)
       (Tropic.X.D.negate _ _ _ _ _ q115 q116) q120 :); have q134 := (Tropic.X.D.plus _ _ _ _ _ _ q79 (Tropic.X.D.plus _ _ _ _ _ _ q93 q121 q127) q133 :); have q136 := (Tropic.X.D.doneNeg _ _ _ _ _ q134 (Tropic.X.NF.atom q8 q15) q135 :);
       have q137 := (Tropic.X.D.good _ _ q18 _ _ (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q15) q136 :); have q138 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q137 q60) q27 q135 :); have q139 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q8 q14
       (Tropic.Step.zero q8)) q138 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q31 q139 :) :); have q143 := (fun (q6 : Tropic.Good q8 false false q11) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q141) q31 (Tropic.Step.prod_right q8 L q11 q16 rfl q6) :); have q144 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q67))) _
       (@Tropic.Mag.weak q8 _ _ _ q20 _ q67 q15 _ (@Tropic.spot_intro q8 _ 2 q15 13 rfl rfl) (Classical.byContradiction q21) q24 (@Tropic.Mag.rootMark q8 _)) :); have q147 := (fun (q145 : Tropic.Good q8 false false L) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q141) q31 (Tropic.Step.prod_left q8 L q11 q16 rfl q145) :); have q148 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 3 L 13 rfl rfl) _ _ q67
       (@mild _ qi1 _ _ _ _ qi2 _ _ _ _ _ _ k) q147 (Tropic.Mag.rootMark q8 (Scale.v polish)) :); have q149 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q141) q31 :);
       have q153 := (Tropic.Mag.ofMul _ _ _ _ q150 _ _ q151 _ _ q152 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16) q149 :); have q154 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 2 q15 13 rfl rfl) _ _ q152
       (Classical.byContradiction q141) q31 (Tropic.Mag.twoMark q8 (Scale.v polish)) :); have q155 := (Tropic.Mag.ofUnit q8
       ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h => q65)) }) (Scale.v polish)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q153 :); have q156 := (Tropic.Mag.plus _ _ _ _ q148 _
       (Tropic.Mag.plus _ _ _ _ q155 _ q154) :); have q161 := (Tropic.Mag.forceOut _ _ _ _ _ _ q151 _ _ q67 q159 q143 _ (Tropic.Mag.plus _ _ _ _ q144 _ q156) q160 :); (Tropic.Mag.finish _ _ q161 :)
     exact Classical.byContradiction q162)
  d2 t u := by
    rw [mul_assoc]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := Scale.R.val (Ray.d2 (e.tok t) (e.tok u))
     let q3 := Scale.R.val (Ray.d2 (d.tok t) (d.tok u))
     let q4 := M * q3
     let q5 := L * q4
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Scale.R.val (Ray.d2 (d'.tok t) (d'.tok u))
     let q10 := q9 - M * q3
     let q11 := max q10 0
     let q13 := Tropic.Step.two q8
     let q14 := q2 - q5
     let q15 := max q14 0
     let q16 := Tropic.Op.mul q8 L q11
     let q18 := Tropic.Op.sub q8 q15 (Tropic.Step.zero q8)
     let q20 := Tropic.Step.one q8
     have q22 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have q23 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 509000000) (Q 510000000) q20) (@Iff.refl _) (Q_gap q22)
     have q24 := Tropic.Step.cmp_link q8 (Scale.v G) (Q 510000000) q20 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q23)
     have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q8)
     have q26 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q27 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)) _ (Tropic.Op.subRow q8 q15 (Tropic.Step.zero q8)) (Tropic.X.NF.atom q8 q15) q25 q26
     let q32 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
     let q33 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) M (nat_lit 1) q32
     let q34 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q33
     have q35 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q32
     have q36 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) M _ _ _ 1 q35
     have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
     have q38 := Tropic.X.NF.mul q8 M q3 q4 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) M (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q32) q34 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4) (Tropic.X.NF.atom q8 M) (Tropic.X.NF.atom q8 q3) q37
     let q39 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))
     have q40 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q33
     have q41 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) L _ _ _ 1 q40
     have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
     have q43 := Tropic.X.NF.mul q8 L q4 q5 q39 q34 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33)) (@Eq.refl (NSA.Obj.El
       (fixed ℝ)) q5) (Tropic.X.NF.atom q8 L) q38 q42
     have q44 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q45 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q46 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q44 q45
     have q47 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q5) (Tropic.X.NF.atom q8 q2) q43 q46
     have q48 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
     have q49 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q49 q50 q48
     have q52 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q53 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q51 q52
     have q54 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q15 q14) (Tropic.X.NF.atom q8 q15) q47 q53
     have q60 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q51 q60 q48
     let q64 := L * q9
     let q65 := max (q2 - q64) 0
     have q66 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h =>
       q65)) }) 5 q65 13 rfl rfl
     have q67 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h =>
       q65)) }) 1 q20 13 rfl rfl
     have q68 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v polish) q20 q65) (@Iff.refl _) (@d2 _ qi1 _ _ _ _ qi2 _ _ _ _ _ _ k t u)
     have q70 := Tropic.checked q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h => q65)) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
     have q74 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q75 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q76 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q8) q65 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
       (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q77 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q75 q76
     let q79 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
     have q80 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q79
     have q81 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) L _ _ _ 1 q80
     have q82 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
     have q83 := Tropic.X.NF.mul q8 L q9 q64 q39 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q79) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q79)) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q64) (Tropic.X.NF.atom q8 L) (Tropic.X.NF.atom q8 q9) q82
     have q84 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q79) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q85 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q84 q45
     have q86 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q64) (Tropic.X.NF.atom q8 q2) q83 q85
     have q87 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q79) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q88 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q87 q50 q48
     have q89 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q90 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q88 q89
     have q91 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q65 (q2 - q64)) (Tropic.X.NF.atom q8 q65) q86 q90
     have q92 := Tropic.X.D.good _ true q15 false _ _ q91 (@Tropic.Op.maxX q8 _ _)
     have q93 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q94 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q79)
     have q95 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q93 q94
     have q96 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q9 q4) (Tropic.X.NF.atom q8 q9) q38 q95
     have q97 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q98 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q99 := @Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
     have q100 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q99)
     have q101 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q98 q100
     have q102 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q97 q101 q100
     have q103 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q11 q10) (Tropic.X.NF.atom q8 q11) q96 q102
     have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q81 rfl
     have q105 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q99
     have q106 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) L _ _ _ 1 q105
     have q107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
     have q108 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q79))
       (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q99))
     have q109 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q104 q107 q108
     have q110 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33))
       (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q99))
       (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q79)))
     have q111 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q42 q109 q110
     have q112 := Tropic.X.NF.mul _ L _ (Tropic.Op.mul q8 L (Tropic.Op.sub q8 q11 q10)) _ _ _ rfl (Tropic.X.NF.atom q8 L) q103 q111
     have q113 := Tropic.Step.prod_sign q8 L (Tropic.Op.sub q8 q11 q10) (Tropic.Op.mul q8 L (Tropic.Op.sub q8 q11 q10)) rfl false false (@nn _ qi1 _ _ _ _ qi2 _ _ _ _ _ _ k) (Tropic.Op.maxX q8 q10 (Tropic.Step.zero q8))
     have q115 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q99) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q116 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q79))
     have q117 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q115 q116
     have q118 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33))
       (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q79))
     have q119 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q117 q118
     have q121 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q122 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q87 q121
     have q123 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33))
       (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q124 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q122 q123
     have q125 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q33)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q126 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q124 q125
     have q127 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q128 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q44 q127 q48
     have q129 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q130 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q128 q129 q48
     have q131 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
     have q132 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q130 q131
     have q134 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q149 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h =>
       q65)) }) 3 L 13 rfl rfl
     have q150 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h =>
       q65)) }) 0 q11 13 rfl rfl
     have q151 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h =>
       q65)) }) 4 q16 13 rfl rfl
     have q156 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v polish) q20 q11) (@Iff.refl _) (@d2 _ qi1 _ _ _ _ qi1 _ _ _ _ _ _ h t u)
     have q157 := Tropic.checked q8 ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h => q65)) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
     have q159 := fun (q1 : ¬AlmostLE (Scale.v polish) q2 q5) => have q21 := (fun (q19 : ¬Tropic.Cmp q8 (Scale.v polish) q20 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q30 := (fun (q17 : ¬Tropic.Cmp q8 q13 q15 q18) =>
       have q28 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q27 q17) (Tropic.X.NF.atom q8 q15) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 q28 :) :);
       have q31 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 :); have q58 := (fun (q55 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q15 q14)) => have q56 := (Tropic.Op.maxComp q8 q14 (Tropic.Step.zero q8) q55 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q31 q56 :) :); have q59 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q58) :); have q62 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.good _ _ q15 _ _ _ q54 q59) q61 :); have q72 := (fun (q63 : Tropic.Cmp q8 q13 q15 q65) => have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ _ _ q20 _ q67 q15 _ (@Tropic.spot_intro q8 _ 2 q15 13 rfl rfl)
       (Classical.byContradiction q21) q24 (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 _ _ q13 q15 _ (@Tropic.spot_intro q8 _ 2 q15 13 rfl rfl) q65 _ q66 q63 q31 (@Tropic.Mag.twoMark q8 _)) :);
       have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ q67 q68 (Tropic.Step.cmp_link _ _ _ _ q63 q31) _ q69 q70 :); (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.X.D.small q8 true q15 true q65 (@Cash.Proof.leaf (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q65 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Tropic.X.NF.atom q8 _) q72 :);
       have q78 := (Tropic.X.D.plus _ _ _ _ _ _ q62 (Tropic.X.D.negate _ _ _ _ _ q73 q74) q77 :); have q140 := (fun (q12 : ¬Tropic.Cmp q8 q13 q15 q16) => have q114 := (Tropic.X.D.small _ true _ true _ _
       (@Tropic.X.NF.mul q8 L q11 q16 q39 _ _ rfl (Tropic.X.NF.atom q8 L) (Tropic.X.NF.atom q8 q11) q107) q12 :); have q120 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q15 false _ _ q112 q113)
       (Tropic.X.D.negate _ _ _ _ _ q114 q115) q119 :); have q133 := (Tropic.X.D.plus _ _ _ _ _ _ q78 (Tropic.X.D.plus _ _ _ _ _ _ q92 q120 q126) q132 :); have q135 := (Tropic.X.D.doneNeg _ _ _ _ _ q133 (Tropic.X.NF.atom q8 q15) q134 :);
       have q136 := (Tropic.X.D.good _ _ q18 _ _ (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q15 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El
       (fixed ℝ)) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q15) q135 :); have q137 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q136 q60) q27 q134 :); have q138 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q8 q14
       (Tropic.Step.zero q8)) q137 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q31 q138 :) :); have q142 := (fun (q6 : Tropic.Good q8 false false q11) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q140) q31 (Tropic.Step.prod_right q8 L q11 q16 rfl q6) :); have q143 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q67))) _
       (@Tropic.Mag.weak q8 _ _ _ q20 _ q67 q15 _ (@Tropic.spot_intro q8 _ 2 q15 13 rfl rfl) (Classical.byContradiction q21) q24 (@Tropic.Mag.rootMark q8 _)) :); have q146 := (fun (q144 : Tropic.Good q8 false false L) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q140) q31 (Tropic.Step.prod_left q8 L q11 q16 rfl q144) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 3 L 13 rfl rfl) _ _ q67
       (@mild _ qi1 _ _ _ _ qi2 _ _ _ _ _ _ k) q146 (Tropic.Mag.rootMark q8 (Scale.v polish)) :); have q148 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q140) q31 :);
       have q152 := (Tropic.Mag.ofMul _ _ _ _ q149 _ _ q150 _ _ q151 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16) q148 :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 2 q15 13 rfl rfl) _ _ q151
       (Classical.byContradiction q140) q31 (Tropic.Mag.twoMark q8 (Scale.v polish)) :); have q154 := (Tropic.Mag.ofUnit q8
       ({ base := 13, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q20) fun h => q15)) (Tropic.fork q8 3 (fun h => L) (Tropic.fork q8 4 (fun h => q16) fun h => q65)) }) (Scale.v polish)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q152 :); have q155 := (Tropic.Mag.plus _ _ _ _ q147 _
       (Tropic.Mag.plus _ _ _ _ q154 _ q153) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ q150 _ _ q67 q156 q142 _ (Tropic.Mag.plus _ _ _ _ q143 _ q155) q157 :); (Tropic.Mag.finish _ _ q158 :)
     exact Classical.byContradiction q159)

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {Ω' : NSA.Obj.{0}} [HFinite Ω'] [Testable Ω'] [Nonempty Ω']
variable {W : B.Obj} {pos' : 0 < W.dim}

/-- Preserve matches between tokens along a sample permutation. -/
def Mirror (d : Deck (room Ω pos)) (e : Deck (room Ω' pos'))
    (g : HPerm Ω) (g' : HPerm Ω') :=
  ∀ t u, (d.tok t).pull g ≈ᵣ[peak G] d.tok u →
    (e.tok t).pull g' ≈ᵣ[peak H] e.tok u

/-- Token cuts allowed. -/
def Safe (d : Deck E) (ok : ∀ w, (E.V w).Sub → Prop) :=
  ∀ t w i, ok w ((d.tok t w).cut i)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
