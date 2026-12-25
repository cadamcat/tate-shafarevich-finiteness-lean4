-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Triangle
public import OAI.NumberTheory.EllipticRank.IPC.Reverse
public import OAI.NumberTheory.EllipticRank.IPC.Entropy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

lemma Ready.triangle (R : D.Ready) {α : Shape P.g} (n : α.vol ≤ P.s.H)
    {x y} (hx : D.machine.Typed α x) (hy : D.machine.Typed α y)
    {τ : E.Trace} {A G : Exact E.Ω} {z : E.Ω → α.Label} (g : τ.Good G)
    (s : A.stamp 0 = A) (e : G = A + tap z)
    (lx : τ.Live A x) (ly : τ.Live A y)
    {f : E.Seat D.machine.fuel} (m : f.root ∉ τ.roots) :
    τ.H G (x-y) ≤
      (τ.enlarge {f.root}).H (G + tap f.sym) (z - D.machine.T f _ x) +
      (τ.enlarge {f.root}).H (G + tap f.sym) (z - D.machine.T f _ y) +
      τ.p (A + tap z (-1)) + 7 * P.s.fee α.vol := by
  subst G
  refine (R.reverse_diff n hx hy g (lx.up Test.fst_le) (ly.up Test.fst_le) m).trans
    (add_le_add ?_ le_rfl)
  have k {x} (h : D.machine.Typed α x) (l : τ.Live A x) :
      (τ.enlarge {f.root}).Live (A + tap f.sym) (D.machine.T f _ x) :=
    (R.works.known _ _ _ h _).trans (.add (Live.enlarge_left l _ _) (.le Test.snd_le))
  refine (Expedition.triangle (by simp [s]) (add_right_comm ..) (f.add_good g m _)
    (k hx lx) (k hy ly)).trans (add_le_add le_rfl ?_)
  rw [add_right_comm, f.add_p (stamp_good g (by simp)) m, zero_mul, add_zero]

namespace Stage

variable {S : D.Stage}

lemma Sound.diagonal (R : D.Ready) (g : S.Sound)
    (t : P.Port) (h : t.stamp.hero = false) (v : t.shape.vol ≤ P.s.M)
    (x y z : D.Tag (.key t)) (mx : x.ticket ∈ S.box)
    (my : y.ticket ∈ S.box) (mz : z.ticket ∈ S.box)
    (nx : x.ticket ≠ z.ticket) (ny : y.ticket ≠ z.ticket) :
    S.τ.H S.foot (x.sig - y.sig) ≤
    t.stamp.rate + P.s.G * (t.stamp.err + P.s.fee t.shape.vol) := by
  refine (R.triangle (α := t.shape) (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         let q3 := Cash.Proof.pre (Scale.H P.s) 1 Cash.Proof.eps
                                         have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Scale.H P.s)) q4
                                         have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Shape.vol t.shape) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Shape.vol t.shape)) q5 q6
                                         have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Shape.vol t.shape) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Shape.vol t.shape)) q9
                                         let q11 : ℝ := Cash.Proof.pre (Nat.cast P.s.M) 1 Cash.Proof.eps
                                         have q12 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Shape.vol t.shape) 1 Cash.Proof.eps))
                                         have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast P.s.M)) q10 q12
                                         have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 v
                                         have q16 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                                         have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q16
                                         have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                                         have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                         have q20 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                         have q21 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                                         have q22 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21)
                                         have q23 := Grains.Proof.lower _ _ _ q22 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q21))
                                         have q24 := Grains.Proof.lower _ _ _ q23 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q21)))
                                         have q25 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q21)))
                                         have q26 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q21)))
                                         have q27 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q24 q25) (Grains.Proof.head _ _ _ _ q26) 0 1 _ 1 _ _ (Grains.Proof.nil (Scale.H P.s)) rfl
                                         have q28 := Grains.Proof.step _ _ _ q24 q25 0 0 _ 1000000 Cash.Proof.eps q3 q27 rfl
                                         have q29 := Grains.Proof.step _ _ _ q23 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q21))) 0 0 _ 1000000000000 Cash.Proof.eps q3 q28 rfl
                                         have q30 := Grains.Proof.step _ _ _ q22 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ q21)) 0 0 _ 1000000000000000000 Cash.Proof.eps q3 q29 rfl
                                         have q31 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21) 1 0 _ 999999999999999999999999 Cash.Proof.eps q3 q30 rfl
                                         have q32 := Grains.Proof.step _ _ _ q19 q20 0 0 _ 63999999999999999999999936 q11 q3 q31 rfl
                                         have q33 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _
                                           (Scale.grain P.s))))) 0 0 _ 2047999999999999999999997952 q11 q3 q32 rfl
                                         have q34 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 65535999999999999999999934464 q11 q3 q33 rfl
                                         have q35 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 65535999999999999999999934464 q11 q3 q34 rfl
                                         have q36 := Grains.Proof.repay 1000000 65535999999999999999999934464 13 q11 q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf
                                           ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q11)) (Grains.Proof.b_one 1000000 rfl) q35 rfl (@Cash.Proof.ajs ℝ _ _ _)
                                         have q37 := @Cash.Proof.hpos ℝ q2 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
                                         have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                                         have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩)
                                           (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q11) rfl
                                         have q40 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                         have q41 := Cash.Proof.hmul _ _ _ _ _ q36 q37 (Cash.Proof.mulL _ _ _ _ _ _ q38 q39 q40)
                                         have q42 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q24 q25) (Grains.Proof.head _ _ _ _ q26)
                                         have q43 := Grains.Proof.pre_pos _ 1 _ q42 Grains.Proof.eps_pos
                                         have q44 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q43 rfl
                                         have q45 := @Cash.Proof.aLeaf ℝ q2 q3 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
                                           (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
                                         have q46 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                         have q47 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q41 q44 (Cash.Proof.left0 _ _ _ _ _ q45 q46)
                                         have q49 := fun (q1 : ¬Shape.vol t.shape ≤ Scale.H P.s) => have q8 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :);
                                           have q15 := (Cash.Proof.hadd _ _ _ _ _ q8 q14 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q9 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :);
                                           have q48 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q15 q47 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q3 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl)
                                           (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q48 :)
                                         exact Classical.byContradiction q49)) (g.toSafe.type mx) (g.toSafe.type my)
    (z := z.sig) g.good (S.base_stamp _) (S.restore_one mz).symm
    (.le (S.in_base mx (by simpa using nx))) (.le (S.in_base my (by simpa using ny)))
    S.fuel_fresh).trans ?_
  have l : S.τ.p (S.base {z.ticket} + tap z.sig (-1)) ≤ -1 * t.stamp.rate + t.stamp.err :=
    g.linear _ mz _ (by norm_num)
  refine (add_le_add (add_le_add (add_le_add
    (g.absorb h mz mx nx.symm _ S.fuel_fresh)
    (g.absorb h mz my ny.symm _ S.fuel_fresh)) l) le_rfl).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := t.stamp.rate
   let q3 := t.stamp.err
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 5)
   let q5 := Shape.vol t.shape
   let q6 := q2 + q3 + (q2 + q3) + (-1 * q2 + q3) + 7 * Scale.fee P.s q5
   let q7 : ℝ := Nat.cast P.s.G
   let q8 := q7 * (q3 + Scale.fee P.s q5)
   have q9 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q10 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q9
   have q11 := Grains.Proof.lower _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q13 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q14 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
   let q15 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q16 := @Cash.Proof.certify _ q15 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Shape.vol_nonneg P.g t.shape)
   have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17)
   have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q7 _ 64 _ q17))
   have q20 := Grains.Proof.lower _ _ _ q19 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q7 _ 64 _ q17)))
   have q21 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q7 _ 64 _ q17)))
   have q22 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q7 _ 64 _ q17)))
   let q23 := Scale.H P.s
   have q24 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22) 1 1 _ 0 _ _ (Grains.Proof.nil q23) rfl
   let q25 := Cash.Proof.pre q23 1 Cash.Proof.eps
   have q26 := Grains.Proof.step _ _ _ q20 q21 0 0 _ 0 q25 q25 q24 rfl
   have q27 := Grains.Proof.step _ _ _ q19 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q7 _ 64 _ q17))) 0 0 _ 0 q25 q25 q26 rfl
   have q28 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q7 _ 64 _ q17)) 0 0 _ 0 q25 q25 q27 rfl
   have q29 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q12 q13) (Grains.Proof.head _ _ _ _ q17) 0 0 _ 0 q25 q25 q28 rfl
   have q30 := Grains.Proof.step _ _ _ q12 q13 0 1 _ 1 q25 q25 q29 rfl
   let q31 := Cash.Proof.pre q7 1 q25
   have q32 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q25 q31 q30 rfl
   have q33 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q25 q31 q32 rfl
   have q34 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 1024 q25 q31 q33 rfl
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
   have q36 := Grains.Proof.repay 1000000 1024 13 q25 q31 (Cash.Proof.node q35 (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q25)) (Grains.Proof.b_one 1000000 rfl) q34 rfl
     (@Cash.Proof.ajs ℝ _ _ _)
   have q37 := @Cash.Proof.hpos ℝ q15 (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q15 q31) rfl
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 7, 0⟩)
     (@Cash.Proof.epsR ℝ q15 q25) rfl
   have q40 := @Cash.Proof.aj ℝ q15 (Cash.Proof.leaf ⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q31) (Cash.Proof.leaf ⟨0, 7, 0⟩ q25)
   have q41 := Cash.Proof.hmul _ _ _ _ _ q36 q37 (Cash.Proof.mulL _ _ _ _ _ _ q38 q39 q40)
   have q42 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q20 q21) (Grains.Proof.head _ _ _ _ q22)
   have q43 := Grains.Proof.pre_pos _ 1 _ q42 Grains.Proof.eps_pos
   have q44 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q12 q13) q43
   have q45 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999993, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q44 rfl
   have q46 := @Cash.Proof.aLeaf ℝ q15 q31 (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999993, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q47 := @Cash.Proof.aj ℝ q15 q35 (Cash.Proof.leaf ⟨0, 7, 0⟩ q25)
   have q48 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q41 q45 (Cash.Proof.left0 _ _ _ _ _ q46 q47)
   let q49 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q50 := Cash.Proof.preR q23 _ _ _ 1 (@Cash.Proof.epsR ℝ q15 q49)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q7 _ _ _ 1 q50) (@Eq.refl Bool true)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 0⟩) (⟨0, 7, 0⟩) q50 rfl
   let q53 := Cash.Proof.pre q23 1 q49
   let q54 := Cash.Proof.pre q7 1 q53
   have q55 := @Cash.Proof.ajs ℝ q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) (Cash.Proof.leaf ⟨0, 7, 0⟩ q53)
   have q56 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q16 q48 (Cash.Proof.mulR _ _ _ _ _ _ q51 q52 q55)
   have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Stamp.nn P t.stamp)
   have q58 := Grains.Proof.step _ _ _ q12 q13 64 65 _ 1 q25 q25 q29 rfl
   let q59 := Cash.Proof.pre q7 64 q25
   let q60 := Cash.Proof.pre q7 65 q25
   have q61 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q59 q60 q58 rfl
   have q62 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q59 q60 q61 rfl
   have q63 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 1024 q59 q60 q62 rfl
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   have q65 := Grains.Proof.repay 1000000 1024 13 q59 q60 (Cash.Proof.node q64 (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q59)) (Grains.Proof.b_one 1000000 rfl) q63 rfl
     (@Cash.Proof.ajs ℝ _ _ _)
   have q66 := @Cash.Proof.hpos ℝ q15 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q15 q60) rfl
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 3, 0⟩)
     (@Cash.Proof.epsR ℝ q15 q59) rfl
   let q69 := Cash.Proof.leaf ⟨0, 3, 0⟩ q59
   have q70 := @Cash.Proof.aj ℝ q15 (Cash.Proof.leaf ⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q60) q69
   have q71 := Cash.Proof.hmul _ _ _ _ _ q65 q66 (Cash.Proof.mulL _ _ _ _ _ _ q67 q68 q70)
   have q72 := Grains.Proof.pre_pos _ 65 _ (Grains.Proof.lower _ _ _ q12 q13) q43
   have q73 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q72 rfl
   have q74 := @Cash.Proof.aLeaf ℝ q15 q60 (⟨3, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999997, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q75 := Cash.Proof.left0 _ _ _ _ _ q74 (@Cash.Proof.aj ℝ q15 q64 q69)
   have q76 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q71 q73 q75
   let q77 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q78 := Cash.Proof.preR q23 _ _ _ 1 (@Cash.Proof.epsR ℝ q15 q77)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q7 _ _ _ 65 q78) (@Eq.refl Bool true)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.preR ℝ _ q7 q77 q25 _ 64 q78) rfl
   let q81 := Cash.Proof.pre q23 1 q77
   let q82 := Cash.Proof.pre q7 65 q81
   let q83 := Cash.Proof.pre q7 64 q81
   have q84 := @Cash.Proof.ajs ℝ q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q82) (Cash.Proof.leaf ⟨0, 3, 0⟩ q83)
   have q85 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q57 q76 (Cash.Proof.mulR _ _ _ _ _ _ q79 q80 q84)
   have q86 := @Cash.Proof.cLeaf ℝ q15 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q15) q86
   let q88 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q15 q88) rfl
   have q90 := Cash.Proof.normMul _ _ _ _ _ q87 (@Cash.Proof.normAtom ℝ q15 q2) q89
   have q91 := @Cash.Proof.aj ℝ q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q88) (Cash.Proof.leaf ⟨1, 0, 0⟩ q77)
   have q92 := Cash.Proof.normAdd _ _ _ _ _ q90 (@Cash.Proof.normAtom ℝ q15 q3) q91
   have q93 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q15 q2) (@Cash.Proof.normAtom ℝ q15 q3) (@Cash.Proof.aj ℝ _ _ _)
   have q94 := @Cash.Proof.aLeaf ℝ q15 q88 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q95 := @Cash.Proof.aLeaf ℝ q15 q77 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q96 := Cash.Proof.both _ _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
   have q97 := @Cash.Proof.aLeaf ℝ q15 q88 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := @Cash.Proof.aLeaf ℝ q15 q77 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q99 := Cash.Proof.both _ _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ _ _ _)
   have q100 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q93 q93 q96) q92 q99
   let q101 := q7 ^ 64
   let q102 := Cash.Proof.pre q101⁻¹ 1 Cash.Proof.eps
   have q103 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q15 q102)
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 (@Eq.refl Bool true)
   have q105 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q15 q5) (@Cash.Proof.normAtom ℝ q15 (q101⁻¹)) q104
   have q106 := Eq.trans (@Cash.Rules.div_rule ℝ q15 q5 q101) q105
   have q107 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q15 (q23⁻¹)) q106 (@Cash.Proof.aj ℝ _ _ _)
   let q108 := Cash.Proof.pre q23⁻¹ 1 Cash.Proof.eps
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q15 q108) rfl
   let q110 := Cash.Proof.pre q5 1 q102
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q15 q110) (@Eq.refl Bool true)
   let q112 := Cash.Proof.leaf ⟨7, 0, 0⟩ q108
   let q113 := Cash.Proof.leaf ⟨7, 0, 0⟩ q110
   have q114 := Cash.Proof.mulR _ _ _ _ _ _ q109 q111 (@Cash.Proof.aj ℝ q15 q112 q113)
   let q115 := Scale.dust P.s + q5 / q101
   have q116 := Cash.Proof.normMul _ q115 _ _ _ (@Cash.Proof.normNat ℝ q15 7) q107 q114
   have q117 := Cash.Proof.normAdd _ _ _ _ _ q100 q116 (@Cash.Proof.both ℝ _ _ _ q112 q113 _ _ _ (@Cash.Proof.aj ℝ _ _ q112) (@Cash.Proof.aj ℝ _ _ q113) (@Cash.Proof.aj ℝ _ _ _))
   have q118 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q15 q77)
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
   have q120 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q15 q110)
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 rfl
   let q122 := Cash.Proof.pre q7 1 q77
   let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q122
   let q124 := Cash.Proof.pre q7 1 q110
   let q125 := Cash.Proof.leaf ⟨1, 0, 0⟩ q124
   have q126 := Cash.Proof.mulR _ _ _ _ _ _ q119 q121 (@Cash.Proof.aj ℝ q15 q123 q125)
   have q127 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q15 q108)
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
   let q129 := Cash.Proof.pre q7 1 q108
   have q130 := @Cash.Proof.ajs ℝ q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q129) (Cash.Proof.node q123 q125)
   have q131 := Cash.Proof.normAdd _ q115 _ _ _ (@Cash.Proof.normAtom ℝ q15 q3) q107 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q132 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q15 q7) q131 (Cash.Proof.mulR _ _ _ _ _ _ q128 q126 q130)
   have q133 := Cash.Proof.normAdd _ q8 _ _ _ (@Cash.Proof.normAtom ℝ q15 q2) q132 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q134 := @Cash.Proof.cLeaf ℝ q15 q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q135 := @Cash.Proof.cLeaf ℝ q15 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q136 := @Cash.Proof.cLeaf ℝ q15 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q137 := @Cash.Proof.cLeaf ℝ q15 q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := @Cash.Proof.both ℝ _ q123 q125 (Cash.Proof.leaf ⟨0, 1, 0⟩ q122) (Cash.Proof.leaf ⟨0, 1, 0⟩ q124) Cash.Proof.z Cash.Proof.z Cash.Proof.z q136 q137 (@Cash.Proof.azl ℝ q15 Cash.Proof.z)
   have q139 := Cash.Proof.both _ _ _ _ _ _ _ q138 q135 (@Cash.Proof.azl ℝ q15 Cash.Proof.z)
   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q139 q134 (@Cash.Proof.azl ℝ q15 Cash.Proof.z)
   have q141 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q88) q112 (Cash.Proof.leaf ⟨0, 1, 0⟩ q88) Cash.Proof.z q112 q135 (@Cash.Proof.azl ℝ q15 q112)
   let q142 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q122) (Cash.Proof.leaf ⟨0, 1, 0⟩ q124)
   have q143 := Cash.Proof.right1 _ _ _ _ _ q141 (@Cash.Proof.aj ℝ q15 q142 q112)
   let q144 := Cash.Proof.leaf ⟨0, 1, 0⟩ q129
   let q145 := Cash.Proof.node q144 q113
   have q146 := @Cash.Proof.aj ℝ q15 (Cash.Proof.leaf ⟨3, 0, 0⟩ q77) q145
   have q147 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q15 q113 q144) q146
   have q148 := @Cash.Proof.aj ℝ q15 (Cash.Proof.node q142 q112) (Cash.Proof.node (Cash.Proof.leaf ⟨3, 0, 0⟩ q77) q145)
   have q149 := Cash.Proof.normSub q6 _ _ _ _ q117 (Cash.Proof.normNeg _ _ _ q133 q140) (Cash.Proof.both _ _ _ _ _ _ _ q143 q147 q148)
   have q151 := Cash.Proof.preB q7 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q15 q77)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q151 rfl
   have q153 := @Cash.Proof.preB ℝ _ q7 q110 Cash.Proof.eps q110 1 64 (@Cash.Proof.epsR ℝ q15 q110)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q153 (@Eq.refl Bool true)
   let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q7 65 q77)
   let q156 := Cash.Proof.pre q7 65 q110
   let q157 := Cash.Proof.leaf ⟨0, 1, 0⟩ q156
   have q158 := Cash.Proof.mulL _ _ _ _ _ _ q152 q154 (@Cash.Proof.aj ℝ q15 q155 q157)
   have q159 := Cash.Proof.preR q7 _ _ _ 64 (@Cash.Proof.epsR ℝ q15 q108)
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q159 rfl
   let q161 := Cash.Proof.leaf ⟨7, 0, 0⟩ (Cash.Proof.pre q7 64 q108)
   have q162 := @Cash.Proof.aj ℝ q15 (Cash.Proof.node q155 q157) q161
   have q163 := Cash.Proof.preR q7 _ _ _ 64 (@Cash.Proof.epsR ℝ q15 q77)
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q163 rfl
   have q165 := Cash.Proof.preB q7 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q15 q108)
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q165 rfl
   have q167 := Cash.Proof.preR q7 _ _ _ 64 (@Cash.Proof.epsR ℝ q15 q110)
   have q168 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q167 rfl
   let q169 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q7 65 q108)
   let q170 := Cash.Proof.pre q7 64 q110
   let q171 := Cash.Proof.leaf ⟨7, 0, 0⟩ q170
   have q172 := Cash.Proof.mulL _ _ _ _ _ _ q166 q168 (@Cash.Proof.aj ℝ q15 q169 q171)
   let q173 := Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre q7 64 q77)
   have q174 := @Cash.Proof.aj ℝ q15 q173 (Cash.Proof.node q169 q171)
   have q175 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q158 q160 q162) (Cash.Proof.mulL _ _ _ _ _ _ q164 q172 q174) (@Cash.Proof.aj ℝ _ _ _)
   have q177 := Cash.Proof.preB q7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q15 Cash.Proof.eps)
   have q178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q177 rfl
   have q179 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q7 _ (@Cash.Proof.normAtom ℝ q15 q7)) q178
   have q180 := Cash.Proof.preB q7 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q15 Cash.Proof.eps)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 rfl
   have q182 := Cash.Proof.preB q7 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q15 Cash.Proof.eps)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q182 rfl
   have q184 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q179 q181) q183
   have q185 := Cash.Proof.preB q7 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q15 Cash.Proof.eps)
   have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q185 rfl
   have q187 := Cash.Proof.preB q7 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q15 Cash.Proof.eps)
   have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q187 rfl
   have q189 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q184 q186) q188
   have q190 := Cash.Proof.preB q7 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q15 Cash.Proof.eps)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q190 rfl
   have q192 := Cash.Proof.preL q7 _ _ _ 64 (@Cash.Proof.epsL ℝ q15 q102)
   have q193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q192 rfl
   have q194 := @Cash.Proof.ajs ℝ q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 64 q102)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q195 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q189 q191) (@Cash.Proof.normAtom ℝ q15 (q101⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q193 q194
   have q196 := @Cash.Proof.preR ℝ _ q5 q102 Cash.Proof.eps q102 1 (@Cash.Proof.epsR ℝ q15 q102)
   have q197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q7 q102 q49 q110 64 1 q196) (@Eq.refl Bool true)
   let q198 := Cash.Proof.pre q7 1 q49
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q15 q198) (@Eq.refl Bool true)
   let q200 := Cash.Proof.leaf ⟨0, 1, 0⟩ q198
   let q201 := Cash.Proof.leaf ⟨1, 0, 0⟩ q156
   have q202 := Cash.Proof.mulL _ _ _ _ _ _ q199 q197 (@Cash.Proof.ajs ℝ q15 q200 q201)
   have q203 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 7, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q15 q49) rfl
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 0⟩) (⟨0, 7, 0⟩) (Cash.Proof.preL q7 _ _ _ 64 q196) rfl
   let q205 := Cash.Proof.leaf ⟨7, 0, 0⟩ q49
   let q206 := Cash.Proof.leaf ⟨0, 7, 0⟩ q170
   have q207 := Cash.Proof.mulL _ _ _ _ _ _ q203 q204 (@Cash.Proof.ajs ℝ q15 q205 q206)
   have q208 := @Cash.Proof.aj ℝ q15 (Cash.Proof.node q201 q200) (Cash.Proof.node q206 q205)
   have q209 := Cash.Proof.heqMul _ _ _ q195 (Cash.Proof.mulR _ _ _ _ _ _ q202 q207 q208)
   have q210 := @Cash.Proof.cLeaf ℝ q15 q170 (⟨7, 0, 0⟩) (⟨0, 7, 0⟩) rfl
   have q211 := @Cash.Proof.left1 ℝ _ q169 q171 q206 Cash.Proof.z q169 q210 (@Cash.Proof.azr ℝ q15 q169)
   let q212 := Cash.Proof.node q173 q169
   have q213 := @Cash.Proof.left1 ℝ _ q173 (Cash.Proof.node q169 q171) q206 q169 q212 q211 (@Cash.Proof.aj ℝ q15 q173 q169)
   have q214 := Cash.Proof.right0 _ _ _ _ _ q213 (@Cash.Proof.aj ℝ q15 q212 q205)
   have q215 := @Cash.Proof.cLeaf ℝ q15 q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q216 := @Cash.Proof.left1 ℝ _ q155 q157 q201 Cash.Proof.z q155 q215 (@Cash.Proof.azr ℝ q15 q155)
   let q217 := Cash.Proof.node q161 q200
   have q218 := Cash.Proof.both _ _ _ _ _ _ _ q216 (@Cash.Proof.aj ℝ q15 q161 q200) (@Cash.Proof.aj ℝ q15 q155 q217)
   have q219 := @Cash.Proof.aj ℝ q15 (Cash.Proof.node q155 q217) (Cash.Proof.node q212 q205)
   have q221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q7 _ _ _ 1 q50) rfl
   have q222 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.preL ℝ _ q7 q108 q25 _ 64 (@Cash.Proof.preR ℝ _ q23 q108 _ q108 1 (@Cash.Proof.epsR ℝ q15 q108))) rfl
   let q223 := Cash.Proof.pre q23 1 q108
   let q224 := Cash.Proof.pre q7 64 q223
   let q225 := Cash.Proof.leaf ⟨7, 0, 0⟩ q224
   let q226 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   have q227 := Cash.Proof.mulL _ _ _ _ _ _ q222 q221 (@Cash.Proof.aj ℝ q15 q225 q226)
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q7 _ _ _ 65 q78) rfl
   let q229 := Cash.Proof.leaf ⟨0, 1, 0⟩ q82
   have q230 := @Cash.Proof.aj ℝ q15 q229 (Cash.Proof.node q225 q226)
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (Cash.Proof.preL q7 _ _ _ 64 q78) rfl
   have q232 := Cash.Proof.preR q23 _ _ _ 1 (@Cash.Proof.epsR ℝ q15 q108)
   have q233 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q7 _ _ _ 65 q232) rfl
   let q234 := Cash.Proof.leaf ⟨3, 0, 0⟩ q83
   let q235 := Cash.Proof.pre q7 65 q223
   let q236 := Cash.Proof.leaf ⟨0, 1, 0⟩ q235
   have q237 := Cash.Proof.mulL _ _ _ _ _ _ q231 q233 (@Cash.Proof.ajs ℝ q15 q234 q236)
   have q238 := Cash.Proof.mLeaf _ _ _ (⟨7, 0, 0⟩) (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) q50 rfl
   let q239 := Cash.Proof.leaf ⟨7, 0, 0⟩ q53
   have q240 := @Cash.Proof.ajs ℝ q15 (Cash.Proof.node q236 q234) q239
   have q241 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q228 q227 q230) (Cash.Proof.mulL _ _ _ _ _ _ q237 q238 q240) (@Cash.Proof.ajs ℝ _ _ _)
   have q243 := @Cash.Proof.preR ℝ _ q7 q223 Cash.Proof.eps q223 64 (@Cash.Proof.epsR ℝ q15 q223)
   have q244 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7, 0⟩) (⟨0, 7, 0⟩) q243 (@Eq.refl Bool true)
   have q245 := Cash.Proof.preR q7 _ _ _ 65 (@Cash.Proof.epsR ℝ q15 q223)
   have q246 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q245 rfl
   let q247 := Cash.Proof.leaf ⟨0, 7, 0⟩ q224
   let q248 := Cash.Proof.leaf ⟨1, 0, 0⟩ q235
   have q249 := Cash.Proof.mulR _ _ _ _ _ _ q244 q246 (@Cash.Proof.ajs ℝ q15 q247 q248)
   let q250 := Cash.Proof.pre q7 64 Cash.Proof.eps
   have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 7, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsL ℝ q15 q250) rfl
   have q252 := @Cash.Proof.epsL ℝ q15 (Cash.Proof.pre q7 65 Cash.Proof.eps)
   have q253 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q252 rfl
   have q254 := Cash.Proof.mulR _ _ _ _ _ _ q251 q253 (@Cash.Proof.aj ℝ _ _ _)
   let q255 := Cash.Proof.leaf ⟨7, 0, 0⟩ q250
   let q256 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q7 65 Cash.Proof.eps)
   have q257 := @Cash.Proof.aj ℝ q15 (Cash.Proof.node q255 q248) (Cash.Proof.node q247 q256)
   have q258 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q15 q255 q248) (@Cash.Proof.ajs ℝ q15 q256 q247) q257
   have q259 := Cash.Proof.preL q23 _ _ _ 1 (@Cash.Proof.epsL ℝ q15 q108)
   have q260 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q259 rfl
   have q261 := @Cash.Proof.ajs ℝ q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q223) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q262 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q15 q23) (@Cash.Proof.normAtom ℝ q15 (q23⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q43 rfl) q260 q261
   have q263 := Cash.Proof.heqMul _ _ _ q262 (Cash.Proof.mulL _ _ _ _ _ _ q254 q249 q258)
   have q264 := @Cash.Proof.cLeaf ℝ q15 q224 (⟨7, 0, 0⟩) (⟨0, 7, 0⟩) rfl
   have q265 := @Cash.Proof.left0 ℝ _ q225 q226 q247 Cash.Proof.z q226 q264 (@Cash.Proof.azl ℝ q15 q226)
   let q266 := Cash.Proof.node q226 q256
   have q267 := @Cash.Proof.right0 ℝ _ q247 q256 (Cash.Proof.node q225 q226) q226 q266 q265 (@Cash.Proof.aj ℝ q15 q226 q256)
   have q268 := Cash.Proof.left1 _ _ _ _ _ q267 (@Cash.Proof.aj ℝ q15 q229 q266)
   have q269 := @Cash.Proof.cLeaf ℝ q15 q235 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q270 := @Cash.Proof.left0 ℝ _ q236 q234 q248 Cash.Proof.z q234 q269 (@Cash.Proof.azl ℝ q15 q234)
   let q271 := Cash.Proof.node q255 q239
   have q272 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q15 q239 q255) q270 (@Cash.Proof.aj ℝ q15 q271 q234)
   have q273 := @Cash.Proof.aj ℝ q15 (Cash.Proof.node q271 q234) (Cash.Proof.node q229 q266)
   have q277 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsR ℝ q15 q250) rfl
   have q278 := Cash.Proof.preB q7 _ _ _ 64 1 (@Cash.Proof.epsL ℝ q15 Cash.Proof.eps)
   have q279 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q278 rfl
   have q280 := Cash.Proof.mulR _ _ _ _ _ _ q277 q279 (@Cash.Proof.aj ℝ q15 q255 q256)
   have q282 := Grains.Proof.step _ _ _ q12 q13 0 1 _ 1 _ _ (Grains.Proof.nil q7) rfl
   let q283 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q284 := Grains.Proof.step _ _ _ q11 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 Cash.Proof.eps q283 q282 rfl
   have q285 := Grains.Proof.step _ _ _ q10 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 Cash.Proof.eps q283 q284 rfl
   have q286 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q9 0 0 _ 1024 Cash.Proof.eps q283 q285 rfl
   let q287 := Cash.Proof.leaf ⟨1, 0, 0⟩ q283
   have q288 := Grains.Proof.repay 1000000 1024 13 Cash.Proof.eps q283 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ Cash.Proof.eps) q287)
     (Grains.Proof.b_one 1000000 rfl) q286 rfl (@Cash.Proof.aj ℝ _ _ _)
   have q289 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 7, 0⟩)
     (@Cash.Proof.epsL ℝ q15 Cash.Proof.eps) rfl
   have q290 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q15 q283) rfl
   have q291 := @Cash.Proof.aj ℝ q15 (Cash.Proof.leaf ⟨0, 7, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q283)
   have q292 := Cash.Proof.hmul _ _ _ _ _ q288 q37 (Cash.Proof.mulL _ _ _ _ _ _ q289 q290 q291)
   have q293 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q12 q13) Grains.Proof.eps_pos
   have q294 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999993, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q293 rfl
   have q295 := @Cash.Proof.aj ℝ q15 (Cash.Proof.leaf ⟨0, 7, 0⟩ Cash.Proof.eps) q287
   have q296 := @Cash.Proof.aLeaf ℝ q15 q283 (⟨7, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999993, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q297 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q292 q294 (Cash.Proof.left1 _ _ _ _ _ q296 q295)
   have q299 := fun (q1 : ¬q6 ≤ q2 + q8) => have q150 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q149 (@Cash.Proof.negLE ℝ _ q6 _ q1) :); have q176 := (Cash.Proof.hmul _ _ _ _ _ q150 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q175 :);
     have q220 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q176 q209 (Cash.Proof.both _ _ _ _ _ _ _ q218 q214 q219) :); have q242 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q220 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q43 rfl) q241 :);
     have q274 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q242 q263 (Cash.Proof.both _ _ _ _ _ _ _ q272 q268 q273) :); have q275 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q85 q274
     (@Cash.Proof.both ℝ _ _ _ _ _ q271 q266 _ (@Cash.Proof.right1 ℝ _ q271 q234 _ _ q271 (@Cash.Proof.cLeaf ℝ _ q83 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q271)) (@Cash.Proof.right0 ℝ _ q229 q266 _ _ q266
     (@Cash.Proof.cLeaf ℝ _ q82 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q266)) (@Cash.Proof.aj ℝ _ q271 q266)) :); have q276 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q56 q275
     (@Cash.Proof.both ℝ _ _ _ q271 q266 q255 q256 _ (@Cash.Proof.right1 ℝ _ q255 q239 _ _ q255 (@Cash.Proof.cLeaf ℝ _ q53 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q255)) (@Cash.Proof.right0 ℝ _ q226 q256 _ _ q256
     (@Cash.Proof.cLeaf ℝ _ q54 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q256)) (@Cash.Proof.aj ℝ _ q255 q256)) :); have q281 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q14 rfl) q276 q280 :);
     have q298 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q281 q297 (@Cash.Proof.both ℝ _ _ _ _ q287 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q283 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q15 Cash.Proof.z)) :); (Cash.Proof.hfalse q298 :)
   exact Classical.byContradiction q299)

lemma State.diag (R : D.Ready) (g : S.State)
    (t : P.Port) (h : t.stamp.hero = false) (v : t.shape.vol ≤ P.s.M)
    (has : S.wallet.Has (.ofFamily fun _ : Fin 3 => .key t)) :
    S.wallet.q.diff (.single P.W t) (.single P.W t) ≤
      t.stamp.rate + P.s.G * (t.stamp.err + P.s.fee t.shape.vol) := by
  obtain ⟨T,p,i,a⟩ := g.draw R has
  let x (j : Fin 3) : D.Tag (.key t) := p.atSlot j
  have m (j) : (x j).ticket ∈ T.box := a (p.mem j)
  have n (j k) (d : j ≠ k) : (x j).ticket ≠ (x k).ticket :=
    fun e => d (p.inj e)
  have s (j) : (Draw.single (x j)).box ⊆ T.box := by simp [m]
  rw [i.diff (.single P.W t) (.single P.W t) (.single (x 0)) (.single (x 1)) (s 0) (s 1)
    (by simpa using n 0 1 (by decide)), Draw.solo_beam, Draw.solo_beam]
  exact i.sound.diagonal R t h v _ _ _ (m _) (m _) (m 2)
    (n _ _ (by decide)) (n _ _ (by decide))

end Stage
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
