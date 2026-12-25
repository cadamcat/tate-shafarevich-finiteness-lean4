-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Line

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
open Tally Growth
variable {G : Scale}

/-- Supported in the half-open interval (a,b]. -/
def VanishesOutside (f : ℝˢ → G.R) (a b : ℝˢ) : Prop :=
  ∀ t, ¬(a < t ∧ t ≤ b) → f t = 0

structure Piece (G : Scale) where
  val : ℝˢ → G.R
  lv : Legal val
  support : ∃ b, G.Mod b ∧ VanishesOutside val (-b) b

namespace Piece
set_option synthInstance.maxSize 1024
universe u

def On (F : Piece G) (a b : ℝˢ) := VanishesOutside F.val a b

instance : CoeFun (Piece G) (fun _ => ℝˢ → G.R) := ⟨val⟩

@[ext] theorem ext {F H : Piece G} (e : ∀ t, F t = H t) : F = H := by
  cases F; cases H; congr; exact funext e

def Rep (p : (ℝˢ → G.R) × ℝˢ) (F : Piece G) : Prop :=
  p.1 = F.val ∧ G.Mod p.2 ∧ F.On (-p.2) p.2

abbrev space :=
  let t := internalSpace Dyn.{0}
  ((t.hom t.witness).prod t).witness

instance : Law (Piece G) space := Law.present Rep

variable {F H : Piece G} {a b c d : ℝˢ}

theorem On.mono (h : F.On a b) (l : c ≤ a) (u : b ≤ d) : F.On c d :=
  fun _ r => h _ fun ⟨x,y⟩ => r ⟨l.trans_lt x,y.trans u⟩

instance : AllLegal (Piece G) := by
  constructor; intro F
  obtain ⟨b,m,s⟩ := F.support
  have l := F.lv
  exact legal_present (R := Rep) (a := (F.val,b)) (by exact fun I => plot_pair (l I) (legal_auto b I)) ⟨rfl,m,s⟩

theorem legal_iff {I : Obj} [Testable I] (x : I → Piece G) :
    Legal x ↔ Legal (fun i => (x i).val) ∧ ∃ b, G.Mod b ∧ ∀ i, (x i).On (-b) b := by
  refine (legal_family_present_iff (fun _ => Rep) x).trans ?_
  constructor
  · rintro ⟨p,_,r⟩
    obtain ⟨b,m,_,h⟩ := Legal.exists_mod_bound (by exact fun I_1 => plot_fun fun J r x a => plot_snd (Plot.app (‹Legal p› J) ‹Plot x›))
      (fun i => (r i).2.1)
    rw [← funext fun i => (r i).1]
    exact ⟨by exact fun I_1 => plot_fun fun J r x a => plot_fst (Plot.app (‹Legal p› J) ‹Plot x›),b,m,fun i =>
      (r i).2.2.mono (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 := (p i).2
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 := Tropic.Op.sub q4 (-b) (-q2)
                          let q6 := Tropic.Op.sub q4 |q2| b
                          let q7 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => -b) fun h => b) (Tropic.fork q4 2 (fun h => Tropic.Step.zero q4) fun h => -q2)) (Tropic.fork q4 5
                            (Tropic.fork q4 4 (fun h => q2) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 |q2| q2) (Tropic.fork q4 7 (fun h => |q2|) fun h => q6))) }
                          have q8 := Tropic.spot_intro q4 q7 2 (Tropic.Step.zero q4) 19 rfl rfl
                          have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 0 (-b) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q7 1 b 19 rfl rfl) _ _ q8 (Tropic.Op.negRow q4 b)
                          have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 3 (-q2) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q7 4 q2 19 rfl rfl) _ _ q8 (Tropic.Op.negRow q4 q2)
                          have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                          have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 8 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q7 1 b 19 rfl rfl) _ _ (Tropic.spot_intro q4 q7 7 (|q2|) 19 rfl rfl) (Tropic.Op.subRow q4 (|q2|) b)
                          have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 6 _ 19 rfl rfl) q2 _ (Tropic.spot_intro q4 q7 4 q2 19 rfl rfl) _ _
                            (@Tropic.spot_intro q4 q7 7 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q2))) _ q12
                          have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q5 _ (@Tropic.spot_intro q4 q7 5 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q7 3 (-q2) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q7 0
                            (-b) 19 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ q13
                          have q15 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q14)
                          have q16 := @Iff.mp _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 (|q2|) b) (h i)
                          have q17 := Tropic.Lin.ofGood q4 q7 true q5 true q6 (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q4 q7 8 q6 19 rfl rfl) q16
                          have q18 := Tropic.spot_intro q4 q7 6 (Tropic.Op.sub q4 |q2| q2) 19 rfl rfl
                          have q19 := Tropic.Lin.ofGood _ _ true q5 false _ _ q18 (Tropic.Op.maxX q4 q2 (-q2))
                          have q20 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q17
                          have q24 := fun (q1 : ¬-b ≤ -q2) => have q22 := (fun (q21 : Tropic.Good q4 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) q21) :);
                            (Tropic.Lin.finish q4 q7 true q5 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
                               (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))
                               (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0 (@Tropic.checked q4 q7 _ 19 rfl rfl) q22 :)
                          exact Classical.byContradiction q24)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                     let q4 := Tropic.Op.sub q3 (p i).2 b
                                                                     have q5 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => b) fun h => (p i).2)) (Tropic.fork q3 3
                                                                       (fun h => Tropic.Op.sub q3 |(p i).2| (p i).2) (Tropic.fork q3 4 (fun h => |(p i).2|) fun h => Tropic.Op.sub q3 |(p i).2| b)) }) 3
                                                                       (Tropic.Op.sub q3 |(p i).2| (p i).2) 13 rfl rfl
                                                                     have q6 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => b) fun h => (p i).2)) (Tropic.fork q3 3
                                                                       (fun h => Tropic.Op.sub q3 |(p i).2| (p i).2) (Tropic.fork q3 4 (fun h => |(p i).2|) fun h => Tropic.Op.sub q3 |(p i).2| b)) }) 2 ((p i).2) 13 rfl rfl
                                                                     have q7 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => b) fun h => (p i).2)) (Tropic.fork q3 3
                                                                       (fun h => Tropic.Op.sub q3 |(p i).2| (p i).2) (Tropic.fork q3 4 (fun h => |(p i).2|) fun h => Tropic.Op.sub q3 |(p i).2| b)) }) 4 (|(p i).2|) 13 rfl rfl
                                                                     have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (|(p i).2|) ((p i).2))
                                                                     have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 1 b 13 rfl rfl) _ _ q7 (Tropic.Op.subRow q3 (|(p i).2|) b)
                                                                     have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                     have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 0 q4 13 rfl rfl) b _ (@Tropic.spot_intro q3 _ 1 b 13 rfl rfl) _ _ q6
                                                                       (@Tropic.Op.subRow q3 _ b))
                                                                     have q12 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q11 _ q10)
                                                                     have q13 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 |(p i).2| b)) (Tropic.Op.leSub q3 (|(p i).2|) b) (h i)
                                                                     have q14 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => b) fun h => (p i).2)) (Tropic.fork q3 3
                                                                       (fun h => Tropic.Op.sub q3 |(p i).2| (p i).2) (Tropic.fork q3 4 (fun h => |(p i).2|) fun h => Tropic.Op.sub q3 |(p i).2| b)) }) 5
                                                                       (Tropic.Op.sub q3 |(p i).2| b) 13 rfl rfl
                                                                     have q15 := Tropic.Op.maxX q3 ((p i).2) (Tropic.Op.neg q3 (p i).2)
                                                                     have q16 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q5 q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                       (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q13)
                                                                     have q20 := fun (q1 : ¬(p i).2 ≤ b) => have q18 := (fun (q17 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ b) q17) :);
                                                                       (Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q4) (Tropic.fork q3 1 (fun h => b) fun h => (p i).2)) (Tropic.fork q3 3
                                                                          (fun h => Tropic.Op.sub q3 |(p i).2| (p i).2) (Tropic.fork q3 4 (fun h => |(p i).2|) fun h => Tropic.Op.sub q3 |(p i).2| b)) }) true q4 true (Tropic.Pack.spot
                                                                          (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                          (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q16) 0
                                                                          (@Tropic.checked q3 _ _ 13 rfl rfl) q18 :)
                                                                     exact Classical.byContradiction q20))⟩
  · rintro ⟨l,b,m,s⟩
    exact ⟨fun i => ((x i).val,b),by exact fun I_1 => plot_fun fun J r x_1 a => plot_pair (Plot.app (l J) ‹Plot x_1›) (legal_auto b J),fun _ => ⟨rfl,m,s _⟩⟩

theorem legal_val : Legal (@val G) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Piece G), Plot x → Plot fun i => (x i).val from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun I x hx => (?_ : Plot fun i => (x i).val)
  exact plot_iff_legal.mpr ((legal_iff x).mp hx.asLegal).1

def make (f : ℝˢ → G.R) (lf : Legal f) (a b) (ma : G.Mod a) (mb : G.Mod b)
    (s : VanishesOutside f a b) : Piece G :=
  ⟨f,lf,max (-a) b,by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := max (-a) b
                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                       let q6 := Tropic.Step.two q5
                       let q8 := Tropic.Step.one q5
                       have q10 := fun (q7 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                       let q12 := Tropic.Op.sub q5 q2 b
                       let q13 := Tropic.Step.zero q5
                       let q14 := Tropic.Op.sub q5 q2 (-a)
                       let q15 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => b) fun h => q2) (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4
                         (fun h => -a) fun h => a) (Tropic.fork q5 6 (fun h => q13) fun h => q14)) }
                       have q18 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                       have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 7 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 (-a) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 (-a))
                       have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) b _ (Tropic.spot_intro q5 q15 0 b 15 rfl rfl) q2 _
                         (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 b)))
                       have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 4 _ 15 rfl rfl) a _ (@Tropic.spot_intro q5 q15 5 a 15 rfl rfl) q13 _
                         (@Tropic.spot_intro q5 q15 6 q13 15 rfl rfl) (@Tropic.Op.negRow q5 a))) _ q23
                       have q25 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q13)
                       have q26 := Tropic.Lin.ofGood q5 q15 true q12 true q13 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q5 q15 6 q13 15 rfl rfl) q25
                       have q27 := Tropic.Lin.plus q5 q15 true q12 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))))
                         (Tropic.Lin.ofZero _ _ true q12 _ q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q26
                       have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 b 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 b)
                       have q61 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                       have q63 := fun (q1 : ¬Scale.Mod G q2) => have q20 := (fun (q3 : Tropic.Cmp q5 q6 q2 b) => have q11 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :);
                         have q16 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 b 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) mb q11 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
                         have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 b 15 rfl rfl) q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5
                         (Scale.v G)) :); have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q16 _ q17) q18 :);
                         (Tropic.Mag.finish _ _ q19 :) :); have q30 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 0 b 15 rfl rfl) q20 :); have q36 := (fun (q29 : ¬Tropic.Cmp q5 q6 q2 q12) =>
                         have q31 := (Tropic.Lin.ofSmall q5 q15 false q2 true q12 (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) q29 :); have q32 := (Tropic.Lin.plus q5 q15 false q2 (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 15 0))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q31 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q33) _ q32 :);
                         (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) _ q34 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
                         (Classical.byContradiction q36) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :); have q42 := (fun (q28 : Tropic.Promo q5 false q12 a) => have q38 := (Tropic.Step.cmp_link _ q6 _ _
                         (Tropic.Step.promo_cmp _ _ _ _ q28) q37 :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5 a 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) ma q38 (Tropic.Mag.rootMark q5
                         (Scale.v G)) :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q6 q2 _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q12 _
                         (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q15 _ q6 q12 _
                         (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) a _ (Tropic.spot_intro q5 q15 5 a 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q28) q37 (Tropic.Mag.twoMark q5 (Scale.v G)))) :);
                         have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q1 q10 _ q40 (@Tropic.checked q5 q15 _ 15 rfl rfl) :);
                         (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Lin.ofNotPromo q5 q15 q12 false a (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q15 5 a 15 rfl rfl) q42 :); have q47 := (fun
                         (q45 : ¬Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Op.maxComp q5 (-a) b q45) :);
                         have q48 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q47) :); have q49 := (Tropic.Lin.ofGood q5 q15 true q12 true q14 (Tropic.Pack.spot (Nat.pow 15 7))
                         (Tropic.spot_intro q5 q15 7 q14 15 rfl rfl) q48 :); have q55 := (fun (q52 : Tropic.Good q5 true true q12) => have q53 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q5 (-a) b) q52 :); (Tropic.Step.cmp_link _ _ _ _
                         (Classical.byContradiction q36) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) q53 :) :); have q57 := (fun (q21 : ¬Tropic.Promo q5 false q12 b) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                         (Tropic.spot_intro q5 q15 0 b 15 rfl rfl) q21 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q49 :);
                         have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q43 _ q50 :); (Tropic.Lin.finish q5 q15 true q12 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl)
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q51) 0
                         (@Tropic.checked q5 q15 _ 15 rfl rfl) q55 :) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) _ _
                         (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.rootMark q5 q6) :); have q60 := (Tropic.Mag.weak _ _ _ q6 _ _
                         (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 b 15 rfl rfl) q58 q37 (Tropic.Mag.rootMark q5 q6) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q5 q15 0 b 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q20 (Tropic.Step.cmp_link _ q6 _ _ q58 q37) _ (Tropic.Mag.plus _ _ _ _ q59 _ q60) q61 :); (Tropic.Mag.finish _ _ q62 :)
                       exact Classical.byContradiction q63),fun _ r => s _ fun h => r (by (set_option backward.isDefEq.respectTransparency false in
                                                                                           rename_i qi1
                                                                                           let q2 := -max (-a) b
                                                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                           let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                           let q5 := Tropic.Op.sub q4 qi1 (max (-a) b)
                                                                                           let q6 := Tropic.Op.sub q4 qi1 a
                                                                                           let q7 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 (max (-a) b) b)
                                                                                                                             (Tropic.fork q4 1 (fun h => b) fun h => max (-a) b)) (Tropic.fork q4 3 (fun h => q5) (Tropic.fork q4 4 (fun h =>
                                                                                                                             qi1) fun h => Tropic.Op.sub q4 qi1 b))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => -a) (Tropic.fork q4 7
                                                                                             (fun h => a) fun h => Tropic.Step.zero q4)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (-a) b) (-a)) fun h => q2)
                                                                                             (Tropic.fork q4 11 (fun h => Tropic.Op.sub q4 qi1 q2) fun h => q6))) }
                                                                                           have q8 := Tropic.spot_intro q4 q7 2 (max (-a) b) 19 rfl rfl
                                                                                           have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 3 q5 19 rfl rfl) _ _ q8 _ _ (Tropic.spot_intro q4 q7 4 qi1 19 rfl rfl)
                                                                                             (Tropic.Op.subRow q4 qi1 (max (-a) b))
                                                                                           have q10 := Tropic.spot_intro q4 q7 5 (Tropic.Op.sub q4 qi1 b) 19 rfl rfl
                                                                                           have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q7 1 b 19 rfl rfl) _ _ (Tropic.spot_intro q4 q7 4 qi1 19 rfl rfl)
                                                                                             (Tropic.Op.subRow q4 qi1 b)
                                                                                           have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q11
                                                                                           have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 0 _ 19 rfl rfl) b _
                                                                                             (Tropic.spot_intro q4 q7 1 b 19 rfl rfl) _ _ q8 (@Tropic.Op.subRow q4 _ b))
                                                                                           have q14 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q12)
                                                                                           have q15 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 qi1 b)) (Tropic.Op.leSub q4 qi1 b) (And.right h)
                                                                                           have q16 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q4 q7 0 _ 19 rfl rfl) (Tropic.Op.maxY q4 (-a) b)
                                                                                           have q17 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))
                                                                                             (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q10 q15)
                                                                                           have q21 := Tropic.spot_intro q4 q7 8 (Tropic.Step.zero q4) 19 rfl rfl
                                                                                           have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 6 (-a) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q7 7 a 19 rfl rfl) _ _ q21
                                                                                             (Tropic.Op.negRow q4 a)
                                                                                           have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 9 _ 19 rfl rfl) _ _
                                                                                             (Tropic.spot_intro q4 q7 6 (-a) 19 rfl rfl) _ _ q8 (@Tropic.Op.subRow q4 _ _)))
                                                                                           have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 11 _ 19 rfl rfl) q2 _
                                                                                             (@Tropic.spot_intro q4 q7 10 q2 19 rfl rfl) qi1 _ (Tropic.spot_intro q4 q7 4 qi1 19 rfl rfl) (@Tropic.Op.subRow q4 qi1 q2)) _
                                                                                             (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q6 _ (Tropic.spot_intro q4 q7 12 q6 19 rfl rfl) a _
                                                                                             (Tropic.spot_intro q4 q7 7 a 19 rfl rfl) qi1 _ (Tropic.spot_intro q4 q7 4 qi1 19 rfl rfl) (@Tropic.Op.subRow q4 qi1 a)))
                                                                                           have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q2 _
                                                                                             (@Tropic.spot_intro q4 q7 10 q2 19 rfl rfl) _ _ q8 _ _ q21 (@Tropic.Op.negRow q4 _))) _ q24
                                                                                           have q26 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                                                                                           have q27 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q4 q7 9 _ 19 rfl rfl) (Tropic.Op.maxX q4 (-a) b)
                                                                                           have q32 := fun (q30 : Tropic.Good q4 true true q6) => Iff.mp (Tropic.Op.ltNot q4 a qi1) (And.left h) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 qi1 a) q30)
                                                                                           have q34 := fun (q20 : ¬Tropic.Promo q4 true q6 (Tropic.Op.sub q4 qi1 q2)) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                             (@Tropic.spot_intro q4 q7 11 _ 19 rfl rfl) q20 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q27 (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 19 11))) q28 :); (Tropic.Lin.finish q4 q7 true q6 true (Tropic.Pack.spot (Nat.pow 19 12))
                                                                                                                                            (Tropic.spot_intro q4 q7 12 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot
                                                                                                                                            (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap
                                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
                                                                                                                                            (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.plus
                                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10))
                                                                                                                                            (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))
                                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11))
                                                                                                                                            (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))
                                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12))
                                                                                                                                            (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))))))
                                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                            (Nat.pow 19 11))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0
                                                                                                                                            (@Tropic.checked q4 q7 _ 19 rfl rfl) q32 :)
                                                                                           have q36 := fun (q19 : Tropic.Op.le q4 qi1 q2) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q34) (@Iff.mp _ _
                                                                                             (@Tropic.Op.leSub q4 qi1 q2) q19)
                                                                                           have q40 := fun (q1 : ¬(q2 < qi1 ∧ qi1 ≤ max (-a) b)) => have q38 := (fun (q18 : Tropic.Good q4 true true q5) => have q37 := (And.intro (Iff.mpr
                                                                                             (Tropic.Op.ltNot q4 q2 qi1) q36) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 qi1 _) q18) :); (q1 q37 :) :);
                                                                                             (Tropic.Lin.finish q4 q7 true q5 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro _ _ 3 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                                                                                (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q17) 0
                                                                                                (@Tropic.checked q4 q7 _ 19 rfl rfl) q38 :)
                                                                                           exact Classical.byContradiction q40))⟩

theorem legal_make : Legal (@make G) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj.El (fixed ℝ) → Scale.R G), Plot x → ∀ (x_1 : ∀ (i : Obj.El ↑I), Legal (x i)), Plot x_1 → ∀ (x_2 : Obj.El ↑I → Obj.El (fixed ℝ)), Plot x_2 → ∀ (x_3 : Obj.El ↑I → Obj.El
    (fixed ℝ)), Plot x_3 → ∀ (x_4 : ∀ (i : Obj.El ↑I), Scale.Mod G (x_2 i)), Plot x_4 → ∀ (x_5 : ∀ (i : Obj.El ↑I), Scale.Mod G (x_3 i)), Plot x_5 → ∀ (x_6 : ∀ (i : Obj.El ↑I), VanishesOutside (x i) (x_2 i) (x_3 i)), Plot x_6 → Plot
    fun i => make (x i) (x_1 i) (x_2 i) (x_3 i) (x_4 i) (x_5 i) (x_6 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
    fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => h J_6 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4) r_5) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j)))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4) r_5)
    (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) r_4) r_5) (fun j => x_3 (ieval r_3 (ieval r_4 (ieval r_5 j)))) (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x_3› r_3) r_4) r_5) (fun j => x_4 (ieval r_4 (ieval r_5 j))) (Plot.reindex (Plot.reindex ‹Plot x_4› r_4) r_5) (fun j => x_5 (ieval r_5 j)) (Plot.reindex ‹Plot x_5› r_5) x_6 ‹Plot x_6›
  refine fun I f hf _lf _l a ha b hb ma _hma mb _hmb s _hs => (?_ : Plot fun i => make (f i) (_lf i) (a i) (b i) (ma i) (mb i) (s i))
  refine plot_iff_legal.mpr (legal_family_present (fun _ => Rep) _
    (fun i => (f i,max (-a i) (b i))) (by exact fun I_1 => plot_fun fun J r x a_1 => plot_pair (Plot.app (Plot.asLegal hf J) ‹Plot x›) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2)
      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => -ρ.2)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.asLegal ha J) ‹Plot x›)))) (Plot.app (Plot.asLegal hb J) ‹Plot x›)))) ?_)
  intro i
  unfold Rep
  dsimp only
  exact ⟨rfl,by (set_option backward.isDefEq.respectTransparency false in
                 let q2 := max (-a i) (b i)
                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                 let q6 := Tropic.Step.two q5
                 let q8 := Tropic.Step.one q5
                 have q10 := fun (q7 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
                 let q12 := Tropic.Op.sub q5 q2 (b i)
                 let q13 := Tropic.Step.zero q5
                 let q14 := Tropic.Op.sub q5 q2 (-a i)
                 let q15 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => b i) fun h => q2) (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4
                   (fun h => -a i) fun h => a i) (Tropic.fork q5 6 (fun h => q13) fun h => q14)) }
                 have q18 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
                 have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 7 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 (-a i) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 (-a i))
                 have q23 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 (b i) 15 rfl rfl) q2 _
                   (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                 have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 5 _ 15 rfl rfl) q13 _
                   (@Tropic.spot_intro q5 q15 6 q13 15 rfl rfl) (@Tropic.Op.negRow q5 _))) _ q23
                 have q25 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q13)
                 have q26 := Tropic.Lin.ofGood q5 q15 true q12 true q13 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q5 q15 6 q13 15 rfl rfl) q25
                 have q27 := Tropic.Lin.plus q5 q15 true q12 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) (Tropic.Lin.ofZero _ _ true q12 _ q24) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 15 6))) q26
                 have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 (b i) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 (b i))
                 have q61 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
                 have q63 := fun (q1 : ¬Scale.Mod G q2) => have q20 := (fun (q3 : Tropic.Cmp q5 q6 q2 (b i)) => have q11 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :);
                   have q16 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 (b i) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (mb i) q11 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
                   have q17 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 (b i) 15 rfl rfl) q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                   have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q16 _ q17) q18 :); (Tropic.Mag.finish _ _ q19 :) :);
                   have q30 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q15 0 (b i) 15 rfl rfl) q20 :); have q36 := (fun (q29 : ¬Tropic.Cmp q5 q6 q2 q12) => have q31 := (Tropic.Lin.ofSmall q5 q15 false q2 true q12
                   (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) q29 :); have q32 := (Tropic.Lin.plus q5 q15 false q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q30 (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 15 2))) q31 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q33) _ q32 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) _ q34 0
                   (@Tropic.checked q5 q15 _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :);
                   have q42 := (fun (q28 : Tropic.Promo q5 false q12 (a i)) => have q38 := (Tropic.Step.cmp_link _ q6 _ _ (Tropic.Step.promo_cmp _ _ _ _ q28) q37 :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 5
                   (a i) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (ma i) q38 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.plus q5 q15 _ _
                   (@Tropic.Mag.weak q5 q15 _ q6 q2 _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1)
                   (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q15 _ q6 q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 5 (a i) 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q28) q37
                   (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q1 q10 _ q40
                   (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Lin.ofNotPromo q5 q15 q12 false (a i) (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q15 5 (a i) 15 rfl rfl) q42 :);
                   have q47 := (fun (q45 : ¬Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Op.maxComp q5 (-a i) (b i) q45) :);
                   have q48 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q47) :); have q49 := (Tropic.Lin.ofGood q5 q15 true q12 true q14 (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q5 q15 7 q14 15 rfl rfl) q48 :);
                   have q55 := (fun (q52 : Tropic.Good q5 true true q12) => have q53 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q5 (-a i) (b i)) q52 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q36) (Tropic.Step.cmp_z q5
                   (Scale.v G) q2 q8 q1) q53 :) :); have q57 := (fun (q21 : ¬Tropic.Promo q5 false q12 (b i)) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 (b i) 15 rfl rfl) q21 :);
                   have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q43 _ q50 :);
                   (Tropic.Lin.finish q5 q15 true q12 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot
                   (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q51) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q55 :) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _
                   (Classical.byContradiction q57) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z q5
                   (Scale.v G) q2 q8 q1) (Tropic.Mag.rootMark q5 q6) :); have q60 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 0 (b i) 15 rfl rfl) q58 q37
                   (Tropic.Mag.rootMark q5 q6) :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 (b i) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q20 (Tropic.Step.cmp_link _ q6 _ _ q58 q37) _
                   (Tropic.Mag.plus _ _ _ _ q59 _ q60) q61 :); (Tropic.Mag.finish _ _ q62 :)
                 exact Classical.byContradiction q63),fun t r => s i t fun h => r (by (set_option backward.isDefEq.respectTransparency false in
                                                                                       let q2 := max (-a i) (b i)
                                                                                       let q3 := -q2
                                                                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                       let q6 := Tropic.Op.sub q5 t q2
                                                                                       let q7 := Tropic.Op.sub q5 t (b i)
                                                                                       let q8 := Tropic.Op.sub q5 t (a i)
                                                                                       let q9 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 q2 (b i))
                                                                                                                         (Tropic.fork q5 1 (fun h => b i) fun h => q2)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => t) fun h =>
                                                                                                                         q7))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => -a i) (Tropic.fork q5 7 (fun h => a i) fun h =>
                                                                                         Tropic.Step.zero q5)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Op.sub q5 q2 (-a i)) fun h => q3) (Tropic.fork q5 11 (fun h =>
                                                                                         Tropic.Op.sub q5 t q3) fun h => q8))) }
                                                                                       have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 3 q6 19 rfl rfl) _ _ (Tropic.spot_intro q5 q9 2 q2 19 rfl rfl) _ _
                                                                                         (Tropic.spot_intro q5 q9 4 t 19 rfl rfl) (Tropic.Op.subRow q5 t q2)
                                                                                       have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 5 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q9 1 (b i) 19 rfl rfl) _ _
                                                                                         (Tropic.spot_intro q5 q9 4 t 19 rfl rfl) (Tropic.Op.subRow q5 t (b i))
                                                                                       have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) _ q11
                                                                                       have q13 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 0 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q9 1
                                                                                         (b i) 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q9 2 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _))
                                                                                       have q14 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q12)
                                                                                       have q15 := @Iff.mp _ (Tropic.Good q5 true true q7) (Tropic.Op.leSub q5 t (b i)) (And.right h)
                                                                                       have q16 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q9 5 q7 19 rfl rfl) q15
                                                                                       have q17 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro q5 q9 0 _ 19 rfl rfl) (Tropic.Op.maxY q5 (-a i) (b i))
                                                                                       have q18 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q16
                                                                                       have q22 := Tropic.spot_intro q5 q9 8 (Tropic.Step.zero q5) 19 rfl rfl
                                                                                       have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 6 (-a i) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q9 7 (a i) 19 rfl rfl) _ _ q22
                                                                                         (Tropic.Op.negRow q5 (a i))
                                                                                       have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 9 _ 19 rfl rfl) _ _
                                                                                         (Tropic.spot_intro q5 q9 6 (-a i) 19 rfl rfl) q2 _ (Tropic.spot_intro q5 q9 2 q2 19 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
                                                                                       have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q9 _ _ (@Tropic.spot_intro q5 q9 11 _ 19 rfl rfl) q3 _
                                                                                         (@Tropic.spot_intro q5 q9 10 q3 19 rfl rfl) t _ (Tropic.spot_intro q5 q9 4 t 19 rfl rfl) (@Tropic.Op.subRow q5 t q3)) _ (@Tropic.Lin.rzNeg q5 q9 _
                                                                                         (@Tropic.Lin.radd q5 q9 q8 _ (Tropic.spot_intro q5 q9 12 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q9 7 (a i) 19 rfl rfl) t _
                                                                                         (Tropic.spot_intro q5 q9 4 t 19 rfl rfl) (@Tropic.Op.subRow q5 t _)))
                                                                                       have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q9 _ (@Tropic.Lin.radd q5 q9 q3 _ (@Tropic.spot_intro q5 q9 10 q3 19 rfl rfl) q2 _
                                                                                         (Tropic.spot_intro q5 q9 2 q2 19 rfl rfl) _ _ q22 (@Tropic.Op.negRow q5 q2))) _ q25
                                                                                       have q27 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
                                                                                       have q28 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q5 q9 9 _ 19 rfl rfl) (Tropic.Op.maxX q5 (-a i) (b i))
                                                                                       have q33 := fun (q31 : Tropic.Good q5 true true q8) => Iff.mp (Tropic.Op.ltNot q5 (a i) t) (And.left h) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 t _) q31)
                                                                                       have q35 := fun (q21 : ¬Tropic.Promo q5 true q8 (Tropic.Op.sub q5 t q3)) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                         (@Tropic.spot_intro q5 q9 11 _ 19 rfl rfl) q21 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q28 (Tropic.Pack.swap
                                                                                         (Tropic.Pack.spot (Nat.pow 19 11))) q29 :); (Tropic.Lin.finish q5 q9 true q8 true (Tropic.Pack.spot (Nat.pow 19 12))
                                                                                                                                        (Tropic.spot_intro q5 q9 12 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                                                                                                        (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 2)))
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 10)))
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                        (Nat.pow 19 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))
                                                                                                                                        (Tropic.Lin.plus _ _ _ _ _ q27 _ q30) 0 (@Tropic.checked q5 q9 _ 19 rfl rfl) q33 :)
                                                                                       have q37 := fun (q20 : Tropic.Op.le q5 t q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q35) (@Iff.mp _ _
                                                                                         (@Tropic.Op.leSub q5 t q3) q20)
                                                                                       have q41 := fun (q1 : ¬(q3 < t ∧ t ≤ q2)) => have q39 := (fun (q19 : Tropic.Good q5 true true q6) => have q38 := (And.intro (Iff.mpr
                                                                                         (Tropic.Op.ltNot q5 q3 t) q37) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 t q2) q19) :); (q1 q38 :) :);
                                                                                         (Tropic.Lin.finish q5 q9 true q6 true (Tropic.Pack.spot (Nat.pow 19 3)) (@Tropic.spot_intro _ _ 3 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                                                                            (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                            (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                            (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q18) 0
                                                                                            (@Tropic.checked q5 q9 _ 19 rfl rfl) q39 :)
                                                                                       exact Classical.byContradiction q41))⟩

def integral (F : Piece G) : G.R :=
  let b := F.support.choose
  let mb := F.support.choose_spec.1
  reval (G.line (-b) b mb.neg mb) F

private theorem up (ma mb mc md) (s : F.On a b) (l : c ≤ a) (u : b ≤ d) :
    reval (G.line a b ma mb) F = reval (G.line c d mc md) F := by
  rw [Scale.reval_line_restrict _ _ mc md l u F.lv]
  congr 1
  funext t; split
  · rfl
  · exact (s _ (by assumption)).symm

theorem integral_eq (ma mb) (s : F.On a b) :
    F.integral = reval (G.line a b ma mb) F := by
  unfold integral
  let u := F.support.choose
  have mu : G.Mod u := F.support.choose_spec.1
  rw [up ma mb (mu.neg.min ma) (mu.max mb) s (min_le_right ..) (le_max_right ..)]
  exact up _ _ _ _ F.support.choose_spec.2 (min_le_left ..) (le_max_left ..)

theorem legal_integral : Legal (@integral G) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Piece G), Plot x → Plot fun i => integral (x i) from fun I => plot_fun fun J r x a => h J x ‹Plot x›
  refine fun I x hx => (?_ : Plot fun i => integral (x i))
  obtain ⟨_,b,m,s⟩ := (legal_iff x).mp hx.asLegal
  rw [funext fun i => integral_eq m.neg m (s i)]
  exact plot_reval (legal_auto (fixed ℝ) I) (legal_auto (Scale.line G (-b) b (Scale.Mod.neg m) m) I)
          (Plot.app (‹Legal fun i => (x i).val› I) (plot_id I))

theorem common (F H : Piece G) :
    ∃ b, G.Mod b ∧ F.On (-b) b ∧ H.On (-b) b :=
  let ⟨_,f,s⟩ := F.support
  let ⟨_,h,t⟩ := H.support
  ⟨_,f.max h,On.mono s (by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1 qi2
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            let q4 := Tropic.Op.sub q3 (-max qi1 qi2) (-qi1)
                            have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) (Tropic.fork q3 1 (fun h => qi1) fun h => max qi1 qi2)) (Tropic.fork q3 4
                              (Tropic.fork q3 3 (fun h => -max qi1 qi2) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -qi1) fun h => q4)) }) 0 (Tropic.Op.sub q3 (max qi1 qi2) qi1) 15 rfl rfl
                            have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) (Tropic.fork q3 1 (fun h => qi1) fun h => max qi1 qi2)) (Tropic.fork q3 4
                              (Tropic.fork q3 3 (fun h => -max qi1 qi2) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -qi1) fun h => q4)) }) 1 qi1 15 rfl rfl
                            have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) (Tropic.fork q3 1 (fun h => qi1) fun h => max qi1 qi2)) (Tropic.fork q3 4
                              (Tropic.fork q3 3 (fun h => -max qi1 qi2) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -qi1) fun h => q4)) }) 2 (max qi1 qi2) 15 rfl rfl
                            have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max qi1 qi2) qi1)
                            have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 15 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl) (@Tropic.Op.negRow q3 _))
                            have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                            have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) qi1 _ q6 _ _ (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl) (@Tropic.Op.negRow q3 qi1)) _
                              (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 6 q4 15 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 15 rfl rfl)
                              (@Tropic.Op.subRow q3 _ _)))
                            have q12 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                            have q13 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxX q3 qi1 qi2)
                            have q14 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.spot (Nat.pow 15 0)) q13
                            have q18 := fun (q1 : ¬-max qi1 qi2 ≤ -qi1) => have q16 := (fun (q15 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q15) :);
                              (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi1) (Tropic.fork q3 1 (fun h => qi1) fun h => max qi1 qi2)) (Tropic.fork q3 4
                                 (Tropic.fork q3 3 (fun h => -max qi1 qi2) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -qi1) fun h => q4)) }) true q4 true (Tropic.Pack.spot (Nat.pow 15 6))
                                 (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
                                 (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 15 3))))))) (Tropic.Pack.spot (Nat.pow 15 0))) q14 0 (@Tropic.checked q3 _ _ 15 rfl rfl) q16 :)
                            exact Classical.byContradiction q18)) (le_max_left ..),On.mono t (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  rename_i qi1 qi2
                                                                                                  have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                  let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                  let q4 := Tropic.Op.sub q3 (-max qi1 qi2) (-qi2)
                                                                                                  have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2)
                                                                                                                                       (Tropic.fork q3 1 (fun h => qi2) fun h => max qi1 qi2)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
                                                                                                    -max qi1 qi2) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -qi2) fun h => q4)) }) 0 (Tropic.Op.sub q3
                                                                                                    (max qi1 qi2) qi2) 15 rfl rfl
                                                                                                  have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2)
                                                                                                                                       (Tropic.fork q3 1 (fun h => qi2) fun h => max qi1 qi2)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
                                                                                                    -max qi1 qi2) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -qi2) fun h => q4)) }) 1 qi2 15 rfl rfl
                                                                                                  have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2)
                                                                                                                                       (Tropic.fork q3 1 (fun h => qi2) fun h => max qi1 qi2)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
                                                                                                    -max qi1 qi2) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -qi2) fun h => q4)) }) 2 (max qi1 qi2) 15 rfl rfl
                                                                                                  have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max qi1 qi2) qi2)
                                                                                                  have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 15 rfl rfl) _ _ q7 _ _
                                                                                                    (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl) (@Tropic.Op.negRow q3 _))
                                                                                                  have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                                                  have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) qi2 _ q6 _ _
                                                                                                    (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl) (@Tropic.Op.negRow q3 qi2)) _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q4 _
                                                                                                    (@Tropic.spot_intro q3 _ 6 q4 15 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 15 rfl rfl)
                                                                                                    (@Tropic.Op.subRow q3 _ _)))
                                                                                                  have q12 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                                                                                  have q13 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxY q3 qi1 qi2)
                                                                                                  have q14 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.spot (Nat.pow 15 0)) q13
                                                                                                  have q18 := fun (q1 : ¬-max qi1 qi2 ≤ -qi2) => have q16 := (fun (q15 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _
                                                                                                    (@Tropic.Op.leSub q3 _ _) q15) :);
                                                                                                    (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max qi1 qi2) qi2)
                                                                                                                               (Tropic.fork q3 1 (fun h => qi2) fun h => max qi1 qi2)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h =>
                                                                                                       -max qi1 qi2) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -qi2) fun h => q4)) }) true q4 true (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                                       (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot
                                                                                                       (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) (Tropic.Pack.spot (Nat.pow 15 0))) q14 0
                                                                                                       (@Tropic.checked q3 _ _ 15 rfl rfl) q16 :)
                                                                                                  exact Classical.byContradiction q18)) (le_max_right ..)⟩

theorem integral_le (h : ∀ t, F t ≤ H t) : F.integral ≤ H.integral := by
  obtain ⟨_,m,s,t⟩ := common F H
  rw [integral_eq m.neg m s,integral_eq m.neg m t]
  (suffices q0 : ∀ (i : Obj.El (fixed ℝ)), F.val i ≤ H.val i from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q5 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El (fixed ℝ)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_val G q1) (@legal_auto _ _ _ (@instAllLegal G) F q1) :); (Plot.app q4 q3 :)
      have q6 := @legal_fun (Obj.El (fixed ℝ)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (fixed ℝ)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => F.val i) q5
      have q7 := Scale.Mod.neg m
      let q8 := Scale.line G (-qi1) qi1 q7 m
      have q9 := Scale.instModMassLine q7 m
      let q10 : ((Obj.El (fixed ℝ) → Scale.R G) → Scale.R G) := reval q8
      have q11 := Scale.instSlimSupportLine q7 m
      have q12 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q10 (instSummatorRElReval q8) (fun i => F.val i) q6
      have q17 := fun (q13 : Probe) (q14 : Obj.El q13.obj → Obj.El (fixed ℝ)) (q15 : Plot q14) => have q16 := (Plot.app (@legal_val G q13) (@legal_auto _ _ _ (@instAllLegal G) H q13) :); (Plot.app q16 q15 :)
      have q18 := @legal_fun (Obj.El (fixed ℝ)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (fixed ℝ)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => H.val i) q17
      have q19 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q10 (instSummatorRElReval q8) (fun i => H.val i) q18
      have q20 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q9 _ (@instSupportSupp (fixed ℝ) q8)
      have q21 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe q10 false) _ _ _ _ q12 q19 True.intro q0)); exact h

/-! ## Exchanging integrals -/
open HMeasure
section
variable {I : Obj.{u}}
variable (μ : HMeasure I) [G.ModMass μ] [SlimSupport μ] (x : I → Piece G) (lx : Legal x)

include lx in
omit [G.ModMass μ] in
theorem support_on_supp : ∃ b, G.Mod b ∧ ∀ i ∈ supp μ, (x i).On (-b) b := by
  have : Testable (SupportObj μ) := SlimSupport.test
  obtain ⟨_,b,n,s⟩ := (legal_iff (fun i : SupportObj μ => x (ival i))).mp (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (lx J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ =>
    ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type u) (fun ρ => ρ.2 → Prop) (IPred I)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type u) (GermKit.U.standard (Type u)) Transfer.Prog.empty I) (HFinset.pred (supp μ))) J) ‹Plot x_1›)))
  exact ⟨b,n,fun i hi => by simpa only [ival_isub] using s (isub i (HFinset.mem_pred.mpr hi))⟩

include lx in
theorem vanish_mix (s : ∀ i ∈ supp μ, (x i).On a b) :
    VanishesOutside (fun t => reval μ (fun i => x i t)) a b := by
  intro t r
  simpa using reval_congr μ (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_val J) (Plot.app (lx J) ‹Plot x_1›)) (legal_auto t J)) (by exact fun I_1 => plot_fun fun J r x a => legal_auto 0 J) (fun i hi =>
    s i hi t r)

def mix (lx : Legal x) : Piece G where
  val t := reval μ (fun i => x i t)
  lv := by exact fun I_1 => plot_fun fun J r x_1 a => plot_reval (legal_auto I J) (legal_auto μ J) (plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (legal_val J_1) (Plot.app (lx J_1) ‹Plot x_2›)) (Plot.app (Plot.asLegal ‹Plot x_1› J_1)
    (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
  support :=
    let ⟨b,m,s⟩ := support_on_supp μ x lx
    ⟨b,m,vanish_mix μ x lx s⟩

theorem mix_on (s : ∀ i ∈ supp μ, (x i).On a b) :
    (mix μ x lx).On a b := vanish_mix μ x lx s

theorem integral_mix :
    (mix μ x lx).integral = reval μ (fun i => (x i).integral) := by
  obtain ⟨b,m,s⟩ := support_on_supp μ x lx
  rw [integral_eq m.neg m (mix_on μ x lx s)]
  exact (reval_comm _ μ (f := fun t i => x i t) (by exact fun I_1 => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (legal_val J_1) (Plot.app (lx J_1) ‹Plot x_2›)) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app
    (legal_ieval_const r J_1) (plot_id J_1))))).trans
    (reval_congr _ (by exact fun I_1 => plot_fun fun J r x_1 a => plot_reval (legal_auto (fixed ℝ) J) (legal_auto (Scale.line G (-b) b (Scale.Mod.neg m) m) J) (plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (legal_val J_1) (Plot.app
       (lx J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_2›)) (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (legal_integral J) (Plot.app (lx J) ‹Plot x_1›)) (fun i hi =>
      (integral_eq m.neg m (s i hi)).symm))

end

private theorem support2 {I : Probe} {K : I → Obj} [∀ i, Testable (K i)]
    (x : ∀ i, K i → Piece G) (lK : Legal K) (lx : Legal x) :
    ∃ b, G.Mod b ∧ ∀ i j, (x i j).On (-b) b := by
  obtain ⟨K,rfl⟩ := lK.internal
  obtain ⟨_,b,n,s⟩ := (legal_iff (fun p : ISigma K => x (ISigma.fst p) (ISigma.snd p))).mp
    (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (lx J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × Sigma ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.fst) (Transfer.Prog.plot_push
          ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) (fun ρ => Sigma ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Type u_1) (↑I ⟶ᵢ fixed (Type u_1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3)
          (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑I) K) J) ‹Plot x_1›))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) × Sigma ρ.2) (fun ρ => ρ.1.2 ρ.2.fst) (fun ρ => ρ.2.snd)
    (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type 3) × (ρ.2 → Type u_1)) (fun ρ => Sigma ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type 3) (fun ρ => ρ.2 → Type u_1) (↑I ⟶ᵢ fixed (Type u_1))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type 3) (GermKit.U.standard (Type 3)) Transfer.Prog.empty ↑I) K) J) ‹Plot x_1›)))
  exact ⟨b,n,fun i j => by rw [← ISigma.apply_mk x i j]; exact s _⟩

theorem legal_mix : Legal (@mix G) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → Obj.El (HMeasure (x i))), Plot x_1 → ∀ (x_2 : ∀ (i : Obj.El ↑I), Scale.ModMass G (x_1 i)), Plot x_2 → ∀ (x_3 : ∀ (i : Obj.El ↑I), SlimSupport
    (x_1 i)), Plot x_3 → ∀ (x_4 : (i : Obj.El ↑I) → Obj.El (x i) → Piece G), Plot x_4 → ∀ (x_5 : ∀ (i : Obj.El ↑I), Legal (x_4 i)), Plot x_5 → Plot fun i => mix (x_1 i) (x_4 i) (x_5 i) from fun I => plot_fun fun J r x a => plot_fun
    fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a => h J_5 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (Plot.reindex
    (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) r_2) r_3) r_4) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))) (Plot.reindex (Plot.reindex (Plot.reindex
    (Plot.reindex ‹Plot x_1› r_1) r_2) r_3) r_4) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 j)))) (Plot.reindex (Plot.reindex (Plot.reindex ‹Plot x_2› r_2) r_3) r_4) (fun j => x_3 (ieval r_3 (ieval r_4 j))) (Plot.reindex
    (Plot.reindex ‹Plot x_3› r_3) r_4) (fun j => x_4 (ieval r_4 j)) (Plot.reindex ‹Plot x_4› r_4) x_5 ‹Plot x_5›
  refine fun I k hk μ hμ m _hm h _hh x hx lx _hl => (?_ : Plot fun i => mix (μ i) (x i) (lx i))
  have : ∀ i, Testable (SupportObj (μ i)) := fun _ => SlimSupport.test
  obtain ⟨b,n,s⟩ := support2 (fun i (j : SupportObj (μ i)) => x i (ival j)) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2)
                                                                                  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1)
    (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.asLegal hk J) ‹Plot x›)) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × Type u_1) (fun ρ => Finset ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.asLegal hk J) ‹Plot x›)) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × Type u_1) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1)
    (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.asLegal hk J) ‹Plot x›)) (Plot.app (Plot.asLegal hμ J) ‹Plot x›)))))))
    (by exact fun I_1 => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (Plot.asLegal hx J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type u_1) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × Type u_1) (fun ρ => ρ.2 → Prop) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal hk J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app
    (legal_ieval_const r J_1) (plot_id J_1))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type u_1) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ =>
    Finset ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal hk J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))
    (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type u_1) × FMeasure ρ.2) (fun ρ => Finset ρ.1.2) (fun ρ => FMeasure.supp ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type u_1) (fun ρ => FMeasure ρ.2)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type u_1) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal hk J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app
    (Plot.asLegal hμ J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))))) ‹Plot x_2›)))
  rw [plot_iff_legal,legal_iff (I := I)]
  refine ⟨?_,b,n,fun i => mix_on _ _ _ fun j hj => ?_⟩
  · simp only [mix]; exact fun I_1 => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a => plot_reval (Plot.app (Plot.asLegal hk J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Plot.app
      (Plot.asLegal hμ J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (plot_fun fun J_2 r_1 x_3 a => Plot.app (Plot.app (legal_val J_2) (Plot.app (Plot.app (Plot.asLegal hx J_2) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_3›)) (Plot.app (Plot.asLegal ‹Plot x_2› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
  · simpa only [ival_isub] using s i (isub j (HFinset.mem_pred.mpr hj))

/-! ## Linearity -/

instance : Zero (Piece G) :=
  ⟨⟨fun _ => 0, by exact fun I => plot_fun fun J r x a => legal_auto 0 J,0,G.mod_zero,fun _ _ => rfl⟩⟩

theorem zero_val (t) : (0 : Piece G) t = 0 := rfl

theorem zero_on : (0 : Piece G).On a b := fun _ _ => rfl

theorem integral_zero : (0 : Piece G).integral = 0 := by
  rw [integral_eq G.mod_zero G.mod_zero zero_on]
  (suffices q0 : ∀ (i : Obj.El (fixed ℝ)), @Eq (Scale.R G) (val 0 i) 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q5 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El (fixed ℝ)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_val G q1) (@legal_auto _ _ _ (@instAllLegal G) 0 q1) :); (Plot.app q4 q3 :)
      have q6 := @legal_fun (Obj.El (fixed ℝ)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (fixed ℝ)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => val 0 i) q5
      have q7 := Scale.mod_zero G
      let q8 := Scale.line G 0 0 q7 q7
      have q9 := Scale.instModMassLine q7 q7
      let q10 : ((Obj.El (fixed ℝ) → Scale.R G) → Scale.R G) := reval q8
      have q11 := Scale.instSlimSupportLine q7 q7
      have q12 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q10 (instSummatorRElReval q8) (fun i => val 0 i) q6
      have q13 := @Sums.zero (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q10 (instSummatorRElReval q8)
      have q14 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q9 _ (@instSupportSupp (fixed ℝ) q8)
      have q15 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq q10 false) _ _ _ _ q12 q13 True.intro q0)); intro; rfl

instance : Add (Piece G) where
  add F H := ⟨fun t => F t + H t, by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (legal_val J) (legal_auto F J)) ‹Plot x›)) (Plot.app (Plot.app (legal_val J) (legal_auto H J)) ‹Plot x›),
    let ⟨b,m,s,t⟩ := common F H
    ⟨b,m,fun _ r => by dsimp only; rw [s _ r,t _ r,add_zero]⟩⟩

instance : SMul G.R (Piece G) where
  smul y F := ⟨fun t => y * F t, by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto y J)) (Plot.app (Plot.app (legal_val J) (legal_auto F J)) ‹Plot x›),
    let ⟨b,m,s⟩ := F.support
    ⟨b,m,fun _ r => by dsimp only; rw [s _ r,mul_zero]⟩⟩

instance : Neg (Piece G) := ⟨fun F => (-1 : G.R) • F⟩
instance : Sub (Piece G) := ⟨fun F H => F + -H⟩

def mulRight (F : Piece G) (a : G.R) := a • F
def div (F : Piece G) (a : G.R) := a⁻¹ • F

variable (F H)
theorem add_val (t) : (F+H) t = F t + H t := rfl
theorem smul_val (y : G.R) (t) : (y • F) t = y * F t := rfl
theorem neg_val (t) : (-F) t = -F t := neg_one_mul _
theorem sub_val (t) : (F-H) t = F t - H t := by
  change (F + -H) t = _
  rw [add_val,neg_val,sub_eq_add_neg]
theorem mulRight_val (y : G.R) (t) : F.mulRight y t = F t * y := mul_comm ..
theorem div_val (y : G.R) (t) : F.div y t = F t / y :=
  (div_eq_inv_mul ..).symm

variable {F H}

theorem On.add (s : F.On a b) (t : H.On a b) : (F+H).On a b :=
  fun _ r => by rw [add_val,s _ r,t _ r,add_zero]
theorem On.smul (s : F.On a b) (y : G.R) : (y • F).On a b :=
  fun _ r => by rw [smul_val,s _ r,mul_zero]
theorem On.neg (s : F.On a b) : (-F).On a b := s.smul _
theorem On.sub (s : F.On a b) (t : H.On a b) : (F-H).On a b := s.add t.neg

theorem legal_add : Legal (fun F H : Piece G => F + H) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Piece G), Plot x → ∀ (x_1 : Obj.El ↑I → Piece G), Plot x_1 → Plot fun i => x i + x_1 i from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x (ieval r j))
    (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I x hx y hy => (?_ : Plot fun i => x i + y i)
  obtain ⟨_,a,m,s⟩ := (legal_iff x).mp hx.asLegal
  obtain ⟨_,b,n,t⟩ := (legal_iff y).mp hy.asLegal
  rw [plot_iff_legal,legal_iff (I := I)]
  exact ⟨show Legal (fun i z => x i z + y i z) by exact fun I_1 => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (Scale.legal_add J_1) (Plot.app (Plot.app (‹Legal fun i => (x i).val› J_1) (Plot.app
                                                    (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_2›)) (Plot.app (Plot.app (‹Legal fun i => (y i).val› J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1)
                                                    (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_2›),_,m.max n,
    fun i => ((s i).mono (by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              let q4 := Tropic.Op.sub q3 (-max a b) (-a)
                              have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) (Tropic.fork q3 1 (fun h => a) fun h => max a b)) (Tropic.fork q3 4
                                (Tropic.fork q3 3 (fun h => -max a b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -a) fun h => q4)) }) 0 (Tropic.Op.sub q3 (max a b) a) 15 rfl rfl
                              have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) (Tropic.fork q3 1 (fun h => a) fun h => max a b)) (Tropic.fork q3 4
                                (Tropic.fork q3 3 (fun h => -max a b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -a) fun h => q4)) }) 1 a 15 rfl rfl
                              have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) (Tropic.fork q3 1 (fun h => a) fun h => max a b)) (Tropic.fork q3 4
                                (Tropic.fork q3 3 (fun h => -max a b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -a) fun h => q4)) }) 2 (max a b) 15 rfl rfl
                              have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max a b) a)
                              have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 15 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl) (@Tropic.Op.negRow q3 _))
                              have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                              have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) a _ q6 _ _ (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl) (@Tropic.Op.negRow q3 a)) _ (@Tropic.Lin.rzNeg q3 _ _
                                (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 6 q4 15 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                              have q12 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                              have q13 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxX q3 a b)
                              have q14 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.spot (Nat.pow 15 0)) q13
                              have q18 := fun (q1 : ¬-max a b ≤ -a) => have q16 := (fun (q15 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q15) :);
                                (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) (Tropic.fork q3 1 (fun h => a) fun h => max a b)) (Tropic.fork q3 4 (Tropic.fork q3 3
                                   (fun h => -max a b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -a) fun h => q4)) }) true q4 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) (Tropic.Pack.spot (Nat.pow 15 0))) q14 0
                                   (@Tropic.checked q3 _ _ 15 rfl rfl) q16 :)
                              exact Classical.byContradiction q18)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                         let q4 := Tropic.Op.sub q3 a (max a b)
                                                                         have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) fun h => a) (Tropic.fork q3 2 (fun h =>
                                                                           max a b) fun h => q4) }) 0 (Tropic.Op.sub q3 (max a b) a) 9 rfl rfl
                                                                         have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) fun h => a) (Tropic.fork q3 2 (fun h =>
                                                                           max a b) fun h => q4) }) 1 a 9 rfl rfl
                                                                         have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) fun h => a) (Tropic.fork q3 2 (fun h =>
                                                                           max a b) fun h => q4) }) 2 (max a b) 9 rfl rfl
                                                                         have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max a b) a)
                                                                         have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 9 rfl rfl) _ _ q7 a _ q6 (@Tropic.Op.subRow q3 a _))
                                                                         have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                         have q11 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxX q3 a b)
                                                                         have q12 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 9 0)) q11
                                                                         have q16 := fun (q1 : ¬a ≤ max a b) => have q14 := (fun (q13 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 a _) q13) :);
                                                                           (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) a) fun h => a) (Tropic.fork q3 2 (fun h =>
                                                                              max a b) fun h => q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q12 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q14 :)
                                                                         exact Classical.byContradiction q16))).add (
                                                   (t i).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                   let q4 := Tropic.Op.sub q3 (-max a b) (-b)
                                                                   have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) b) (Tropic.fork q3 1 (fun h => b) fun h =>
                                                                                                        max a b)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => -max a b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -b) fun h =>
                                                                     q4)) }) 0 (Tropic.Op.sub q3 (max a b) b) 15 rfl rfl
                                                                   have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) b) (Tropic.fork q3 1 (fun h => b) fun h =>
                                                                                                        max a b)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => -max a b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -b) fun h =>
                                                                     q4)) }) 1 b 15 rfl rfl
                                                                   have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) b) (Tropic.fork q3 1 (fun h => b) fun h =>
                                                                                                        max a b)) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => -max a b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -b) fun h =>
                                                                     q4)) }) 2 (max a b) 15 rfl rfl
                                                                   have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max a b) b)
                                                                   have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 15 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl)
                                                                     (@Tropic.Op.negRow q3 _))
                                                                   have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                   have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) b _ q6 _ _ (@Tropic.spot_intro q3 _ 4 _ 15 rfl rfl)
                                                                     (@Tropic.Op.negRow q3 b)) _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 6 q4 15 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 3 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                                                                   have q12 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                                                   have q13 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxY q3 a b)
                                                                   have q14 := Tropic.Lin.plus _ _ _ _ _ q12 (Tropic.Pack.spot (Nat.pow 15 0)) q13
                                                                   have q18 := fun (q1 : ¬-max a b ≤ -b) => have q16 := (fun (q15 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q15) :);
                                                                     (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) b) (Tropic.fork q3 1 (fun h => b) fun h => max a b))
                                                                                                (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => -max a b) fun h => Tropic.Step.zero q3) (Tropic.fork q3 5 (fun h => -b) fun h =>
                                                                        q4)) }) true q4 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 5)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) (Tropic.Pack.spot (Nat.pow 15 0))) q14 0 (@Tropic.checked q3 _ _ 15 rfl rfl) q16 :)
                                                                   exact Classical.byContradiction q18)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                              let q4 := Tropic.Op.sub q3 b (max a b)
                                                                                                              have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) b)
                                                                                                                                                   fun h => b) (Tropic.fork q3 2 (fun h => max a b) fun h => q4) }) 0 (Tropic.Op.sub q3
                                                                                                                (max a b) b) 9 rfl rfl
                                                                                                              have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) b)
                                                                                                                                                   fun h => b) (Tropic.fork q3 2 (fun h => max a b) fun h => q4) }) 1 b 9 rfl rfl
                                                                                                              have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) b)
                                                                                                                                                   fun h => b) (Tropic.fork q3 2 (fun h => max a b) fun h => q4) }) 2 (max a b) 9 rfl rfl
                                                                                                              have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (max a b) b)
                                                                                                              have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q4 _ (@Tropic.spot_intro q3 _ 3 q4 9 rfl rfl) _ _ q7 b _ q6
                                                                                                                (@Tropic.Op.subRow q3 b _))
                                                                                                              have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                                                                                              have q11 := Tropic.Lin.ofGood _ _ true q4 false _ _ q5 (Tropic.Op.maxY q3 a b)
                                                                                                              have q12 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 9 0)) q11
                                                                                                              have q16 := fun (q1 : ¬b ≤ max a b) => have q14 := (fun (q13 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _
                                                                                                                (@Tropic.Op.leSub q3 b _) q13) :);
                                                                                                                (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max a b) b) fun h =>
                                                                                                                                           b) (Tropic.fork q3 2 (fun h => max a b) fun h => q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 3))
                                                                                                                   (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot
                                                                                                                   (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q12 0
                                                                                                                   (@Tropic.checked q3 _ _ 9 rfl rfl) q14 :)
                                                                                                              exact Classical.byContradiction q16)))⟩

theorem legal_smul : Legal (fun (y : G.R) (F : Piece G) => y • F) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Scale.R G), Plot x → ∀ (x_1 : Obj.El ↑I → Piece G), Plot x_1 → Plot fun i => x i • x_1 i from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => h J_1 (fun j => x (ieval r j))
    (Plot.reindex ‹Plot x› r) x_1 ‹Plot x_1›
  refine fun I y hy x hx => (?_ : Plot fun i => y i • x i)
  obtain ⟨_,a,m,s⟩ := (legal_iff x).mp hx.asLegal
  rw [plot_iff_legal,legal_iff (I := I)]
  exact ⟨show Legal (fun i z => y i * x i z) by exact fun I_1 => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (Scale.legal_mul J_1) (Plot.app (Plot.asLegal hy J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1)
                                                  (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (‹Legal fun i => (x i).val› J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1) (Plot.app (legal_ieval_const r J_1)
                                                  (plot_id J_1)))) ‹Plot x_2›),_,m,fun i => (s i).smul _⟩

theorem legal_neg : Legal (fun F : Piece G => -F) := by
  change Legal (fun F : Piece G => (-1 : G.R) • F)
  exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_smul J) (legal_auto (-1) J)) ‹Plot x›

theorem legal_sub : Legal (fun F H : Piece G => F - H) := by
  change Legal (fun F H : Piece G => F + -H)
  exact fun I =>
          plot_fun fun J r x a =>
            plot_fun fun J_1 r x_1 a =>
              Plot.app
                (Plot.app (legal_add J_1)
                  (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))
                (Plot.app (legal_neg J_1) ‹Plot x_1›)

theorem legal_mulRight : Legal (@mulRight G) := by unfold mulRight; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_smul J_1) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1)))

theorem legal_div_const (y : G.R) : Legal (fun F : Piece G => F.div y) := by
  unfold div; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_smul J) (legal_auto y⁻¹ J)) ‹Plot x›

variable (F H)

theorem integral_add : (F+H).integral = F.integral + H.integral := by
  obtain ⟨_,m,s,t⟩ := common F H
  rw [integral_eq m.neg m (s.add t),integral_eq m.neg m s,integral_eq m.neg m t]
  (suffices q0 : ∀ (i : Obj.El (fixed ℝ)), (F + H).val i = F.val i + H.val i from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q3 := fixed ℝ
      have q6 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@legal_val G q1) (@legal_auto _ _ _ (@instAllLegal G) (F + H) q1) :); (Plot.app q5 q4 :)
      let q7 : (Space.{1}) := Space.witness (internalSpace Dyn)
      have q8 := @legal_fun (Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q7 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => (F + H).val i) q6
      have q9 := Scale.Mod.neg m
      let q10 := Scale.line G (-qi1) qi1 q9 m
      have q11 := Scale.instModMassLine q9 m
      let q12 : ((Obj.El q3 → Scale.R G) → Scale.R G) := reval q10
      have q13 := Scale.instSlimSupportLine q9 m
      have q14 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q3) q12 (instSummatorRElReval q10) (fun i => (F + H).val i) q8
      have q19 := fun (q15 : Probe) (q16 : Obj.El q15.obj → Obj.El q3) (q17 : Plot q16) => have q18 := (Plot.app (@legal_val G q15) (@legal_auto _ _ _ (@instAllLegal G) F q15) :); (Plot.app q18 q17 :)
      have q20 := @legal_fun (Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q7 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => F.val i) q19
      have q21 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q3) q12 (instSummatorRElReval q10) (fun i => F.val i) q20
      have q26 := fun (q22 : Probe) (q23 : Obj.El q22.obj → Obj.El q3) (q24 : Plot q23) => have q25 := (Plot.app (@legal_val G q22) (@legal_auto _ _ _ (@instAllLegal G) H q22) :); (Plot.app q25 q24 :)
      have q27 := @legal_fun (Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q7 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => H.val i) q26
      have q28 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El q3) q12 (instSummatorRElReval q10) (fun i => H.val i) q27
      have q29 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q13 q11 _ (@instSupportSupp q3 q10)
      have q30 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq q12 false) _ _ _ _ q14 (Sums.add _ q21 q28) True.intro q0)); intro; rfl

theorem integral_smul (y : G.R) : (y • F).integral = y * F.integral := by
  obtain ⟨_,m,s⟩ := F.support
  rw [integral_eq m.neg m (On.smul s y),integral_eq m.neg m s]
  (suffices q0 : ∀ (i : Obj.El (fixed ℝ)), (y • F).val i = y * F.val i from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q5 := fun (q1 : Probe) (q2 : Obj.El q1.obj → Obj.El (fixed ℝ)) (q3 : Plot q2) => have q4 := (Plot.app (@legal_val G q1) (@legal_auto _ _ _ (@instAllLegal G) (y • F) q1) :); (Plot.app q4 q3 :)
      have q6 := @legal_fun (Obj.El (fixed ℝ)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (fixed ℝ)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => (y • F).val i) q5
      have q7 := Scale.Mod.neg m
      let q8 := Scale.line G (-qi1) qi1 q7 m
      have q9 := Scale.instModMassLine q7 m
      let q10 : ((Obj.El (fixed ℝ) → Scale.R G) → Scale.R G) := reval q8
      have q11 := Scale.instSlimSupportLine q7 m
      have q12 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q10 (instSummatorRElReval q8) (fun i => (y • F).val i) q6
      have q17 := fun (q13 : Probe) (q14 : Obj.El q13.obj → Obj.El (fixed ℝ)) (q15 : Plot q14) => have q16 := (Plot.app (@legal_val G q13) (@legal_auto _ _ _ (@instAllLegal G) F q13) :); (Plot.app q16 q15 :)
      have q18 := @legal_fun (Obj.El (fixed ℝ)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (fixed ℝ)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => F.val i) q17
      have q19 := @Sums.self (Scale.R G) Scale.instFieldR (Obj.El (fixed ℝ)) q10 (instSummatorRElReval q8) (fun i => F.val i) q18
      have q20 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q11 q9 _ (@instSupportSupp (fixed ℝ) q8)
      have q21 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq q10 false) _ _ _ _ q12 (Sums.mul_left _ y q19) True.intro q0)); intro; rfl

theorem integral_neg : (-F).integral = -F.integral :=
  (integral_smul F (-1)).trans (neg_one_mul _)

theorem integral_sub : (F-H).integral = F.integral - H.integral :=
  (integral_add F (-H)).trans (by rw [integral_neg,sub_eq_add_neg])

theorem integral_mulRight (y : G.R) : (F.mulRight y).integral = F.integral * y :=
  (integral_smul F y).trans (mul_comm ..)
theorem integral_div (y : G.R) : (F.div y).integral = F.integral / y :=
  (integral_smul F y⁻¹).trans (div_eq_inv_mul ..).symm

end Piece
end OAI.NumberTheory.RankCircuits.NSA


