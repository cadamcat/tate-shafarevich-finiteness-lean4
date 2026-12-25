-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Virtual.Value
public import OAI.NumberTheory.RankCircuits.Virtual.Recover

/-!
# Horizontal split at the crossing; sensor test soundness.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


open Chip NumberField

variable {K α : Type} [Field K] {m : Sensor K α} {x : ℝ} {v : K →+* L}

def Integral (v : K →+* L) := ∀ i : 𝓞 K, ‖v i‖ ≤ 1

abbrev Interior (m : Sensor K α) (x) := x ∈ Ioo m.minus m.plus

lemma Interior.size (h : Interior m x) : 0 < m.size := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q3 := Cash.Proof.pre m.size 1 Cash.Proof.eps
   have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 m.size) q4
   have q6 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q5 q6
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.center) q5 (@Cash.Proof.aj ℝ _ _ _)
   let q10 := Cash.Proof.pre m.center 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q13 := Cash.Proof.both _ _ _ _ _ _ _ q11 q12 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   let q14 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 x) (Cash.Proof.normNeg _ _ _ q9 q13) (Cash.Proof.right0 _ _ _ _ _ q15 q16)
   have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (And.left h)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q14) rfl
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q10) rfl
   have q22 := Cash.Proof.mulL _ _ _ _ _ _ q20 q21 (@Cash.Proof.aj ℝ _ _ _)
   have q23 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 1⟩ q14) (Cash.Proof.leaf ⟨0, 1, 1⟩ q10)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q3)
   have q24 := Cash.Proof.hmul _ _ _ _ _ q18 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q22 q19 q23)
   have q25 := @Cash.Proof.cLeaf ℝ q2 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q26 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 x) q25
   have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.center) (@Cash.Proof.normAtom ℝ q2 m.size) (@Cash.Proof.aj ℝ _ _ _)) q26 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _))
   have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (And.right h)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q2 q14) rfl
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q2 q10) rfl
   have q31 := Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj ℝ _ _ _)
   have q32 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q14) (Cash.Proof.leaf ⟨1, 0, 1⟩ q10)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q3)
   have q33 := Cash.Proof.hmul _ _ _ _ _ q28 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q31 q19 q32)
   have q34 := @Cash.Proof.aLeaf ℝ q2 q3 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
   have q35 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
   have q36 := @Cash.Proof.cLeaf ℝ q2 q14 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q37 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q39 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q24 q33 (Cash.Proof.both _ _ _ _ _ _ _ q38 q34 q35)
   have q41 := fun (q1 : ¬0 < m.size) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.negLT _ _ _ q1) :); have q40 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q39 q12 :); (Cash.Proof.hfalse q40 :)
   exact Classical.byContradiction q41)

abbrev peak (m : Sensor K α) := (m.band.a+m.band.b)/2

lemma peak_pos (m : Sensor K α) : 0 < peak m := by (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1
                                                    let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                    have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                      (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (Band.pos' m.band)
                                                    have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    have q5 := @Cash.Rules.div_rule ℝ q2 (m.band.a + m.band.b) 2
                                                    have q6 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                    have q7 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q6
                                                    have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.band.a) (@Cash.Proof.normAtom ℝ q2 m.band.b) (@Cash.Proof.ajs ℝ _ _ _)
                                                    have q9 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre m.band.b 1 Cash.Proof.eps)
                                                    have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q9 rfl
                                                    have q11 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre m.band.a 1 Cash.Proof.eps)
                                                    have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q11 rfl
                                                    have q13 := Cash.Proof.mulL _ _ _ _ _ _ q10 q12 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q14 := Eq.trans q5 (Cash.Proof.normMul _ _ _ _ _ q8 q7 q13)
                                                    have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre m.band.b 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                    have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre m.band.a 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                    have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                    have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q14 q17) (@Cash.Proof.azl ℝ _ _)
                                                    have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q9 rfl
                                                    have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q11 rfl
                                                    have q22 := Cash.Proof.mulL _ _ _ _ _ _ q20 q21 (@Cash.Proof.aj ℝ _ _ _)
                                                    have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 m.band.a) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
                                                      (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (Band.pos m.band)
                                                    have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre m.band.a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q26 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre m.band.b 1 Cash.Proof.eps))
                                                    have q28 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre m.band.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q30 := fun (q1 : ¬0 < peak m) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (Cash.Proof.negLT _ _ _ q1) :); have q23 := (Cash.Proof.hmul _ _ _ _ _ q19
                                                      (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q22 :); have q27 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q23 q24 (Cash.Proof.left1 _ _ _ _ _ q25 q26) :);
                                                      have q29 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q3 q27 q28 :); (Cash.Proof.hfalse q29 :)
                                                    exact Classical.byContradiction q30)

abbrev rightH (m : Sensor K α) := -(m.band.a*m.size)
abbrev leftH (m : Sensor K α) := m.band.b*m.size

abbrev readVal (v : K →+* L) (m : Sensor K α) := fun i => v (m.read i)
abbrev readWord (S : Scene) (v : K →+* L) (m : Sensor K α) : Word S L α := .leaf (readVal v m)

namespace World
variable [Finite α] [Nonempty α] {W : World S v α}

open Fence

omit [Finite α] [Nonempty α] in
lemma holds_read (hr : W.c.Holds (S.core x) m.read) :
    W.c.Holds (S.core x) (readVal v m) := hr.comp (fun i => v i)

lemma value_read (hr : W.c.Holds (S.core x) m.read) :
    W.value x (readWord S v m) = W.val x (reading v m) :=
  W.value_leaf (holds_read hr)

/-- Signal supported on a half, representing there the sensor reading. -/
structure Piece (W : World S v α) (m : Sensor K α) (x : ℝ) {F : Frame S} (f : Fence F)
    (z : Sig S L α) : Prop where
  tap : W.Tap z (rod (S.core x) 0)
  steep : W.Steep z x f
  ne : f.b ≠ 0
  eq : W.e x F f.side (W.value x (readWord S v m)) = W.val x z

variable {F : Frame S} {f : Fence F} {z w : Sig S L α}

lemma Steep.fixed (h : W.Steep z x f) (ne : f.b ≠ 0) {y} (e : W.Eval y z) :
    W.e y F f.side (W.val y z) = W.val y z :=
  (e_fixed (Path.single f ne).cell).mpr ((keeps_singleton.mpr h).band (Path.single f ne) e)

lemma piece (ne : f.b ≠ 0) (hr : W.c.Holds (S.core x) m.read)
    (tz : W.Tap z (rod (S.core x) 0)) (sz : W.Steep z x f)
    (tw : W.Tap w (rod (S.core x) 0)) (sw : W.Steep w x f.flip)
    (add : reading v m = z + w) :
    W.Piece m x f z := by
  refine ⟨tz,sz,ne,?_⟩
  have nr : f.flip.b ≠ 0 := neg_ne_zero.mpr ne
  have zero : W.e x F f.side (W.val x w) = 0 :=
    (W.action x).disjoint_range F (Path.single _ ne).cell (Path.single _ nr).cell
      (fence_disjoint f) (sw.fixed nr tw.eval)
  rw [value_read hr, add, tz.eval.val_add tw.eval, map_add, zero, add_zero, sz.fixed ne tz.eval]

lemma slice (I : Integral v) (hr : W.c.Holds (S.core x) m.read) (F : Frame S) :
    ∃ z w, W.Piece m x (east F (peak m)) z ∧ W.Piece m x (west F (peak m)) w ∧
      reading v m = z + w := by
  have h : W.Tapped F (reading v m) {axis F x 0} := by
    refine tapped_singleton.mpr ?_
    rw [plot_axis]
    exact W.tap_leaf (holds_read hr) fun i => by simpa [readVal] using I (m.read i)
  have ax := Finset.mem_singleton_self (axis F x 0)
  have p : 0 < (east F (peak m)).b := peak_pos m
  obtain ⟨z,w,b,eq⟩ := split_exact h ax p.le (.inr ⟨rfl,_,rfl⟩)
  have l := b.left.on_axis ax
  have r := b.right.on_axis ax
  refine ⟨z,w,piece p.ne' hr l b.left_steep r b.right_steep eq,
    piece (neg_ne_zero.mpr p.ne') hr r b.right_steep l ?_ (eq.trans (add_comm ..)), eq⟩
  simpa using b.left_steep

/-- Expose a present sensor's recipe; after expansion the
sensor itself can be kept. -/
lemma sensor_taps (mem : m ∈ W.c.sensors) (pos : 0 < m.size) :
    ∃ z w, W.Tap z (rod (S.core m.plus) (rightH m)) ∧
      W.Tap w (rod (S.core m.minus) (leftH m)) ∧ reading v m = z+w := by
  obtain ⟨c,hc⟩ : ∃ c, W.c = c + Config.sensor m := by
    refine ⟨⟨W.c.records,W.c.sensors.erase m⟩,?_⟩
    ext1 <;> simp
    rw [add_comm,Multiset.singleton_add,Multiset.cons_erase mem]
  have good : c.Good := (Config.good_add.mp (hc ▸ W.good)).1
  let s : Shape S.Site := fun _ => sensorSplit S pos
  have p (n) : minus S m ∈ (s n).B.pairs := by simp [s,sensorSplit,Book.single,Book.pairs]
  have e : W.Exposes (name (reading v m) s) (reading v m) s := by
    apply Can.split (can_of (P:=fun _ => True) fun _ _ => trivial)
    refine fun t _ => ⟨by simp [reading,vars_ofFun], fun r hr => ?_⟩
    let a : Extra S _ _ _ := .split r (reading v m) s
    rw [hc, W.eng.free_sensor good pos (variableAt r) _, W.eng.sensor good pos r hr]
    have ha : a ∈ t + {a} := by simp
    exact Eventually.of_forall fun n =>
      ⟨⟨a,ha,.inl ⟨rfl,_,p n,fits_refl _⟩⟩,⟨a,ha,.inr ⟨rfl,fits_refl _⟩⟩⟩
  exact ⟨_,_,e.lo,e.row (Eventually.of_forall fun n => ⟨_,p n,fits_refl _⟩),
    (sub_add_cancel ..).symm⟩

lemma sensor (I : Integral v) (mem : m ∈ W.c.sensors) (hx : Interior m x)
    (hr : W.c.Holds (S.core x) m.read) (F : Frame S)
    (i : Band) (t) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ m.tent x r) :
    W.profile x ((readWord S v m).cut F (F.slab i) (F.slab_cell i)) ≤ exp (-t) := by
  obtain ⟨z,w,a,b,sum⟩ := slice I hr F
  obtain ⟨r,l,tr,tl,rl⟩ := sensor_taps mem hx.size
  have dif : r - z = w - l := by
    rw [← sub_eq_iff_eq_add.mpr rl,sum]; abel
  have ev : W.Eval x (r-z) := by
    refine Eval.bridge ?_ (tr.eval.sub (a.steep.right a.tap.eval hx.2)) hx
    rw [dif]; exact (b.steep.left b.tap.eval hx.1).sub tl.eval
  have er : W.Eval x r := by simpa using ev.add a.tap.eval
  have el : W.Eval x l := by simpa [dif] using b.tap.eval.sub ev
  rw [profile, W.value_cut, value_read hr, rl, er.val_add el, map_add]
  refine (W.ultra x ..).trans (max_le ?_ ?_)
  · rw [← site_core F] at tr
    refine tr.lower_bound (F.slab_cell i) er t fun k hk => ?_
    rw [real_inner_smul_left,F.inner_H]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     let q2 := WithLp.fst k
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q4
     let q6 := (Sensor.plus m - x) * q2 - m.band.a * m.size
     let q7 := (Sensor.minus m - x) * q2 + m.band.b * m.size
     let q8 := min q6 q7
     let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
     have q10 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q8) q5 q10
     have q12 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q11 (ht _ hk)
     let q13 := Cash.Proof.pre x 1 Cash.Proof.eps
     have q14 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q13)
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
     have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ q3 q2) q15
     have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q16 (@Cash.Proof.ajs ℝ _ _ _)
     have q18 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre m.size 1 Cash.Proof.eps)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m.band.a _ _ _ 1 q18) rfl
     have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 m.band.a) (@Cash.Proof.normAtom ℝ q3 m.size) q19
     let q21 := Cash.Proof.pre m.band.a 1 (Cash.Proof.pre m.size 1 Cash.Proof.eps)
     have q22 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Sensor.plus m) _ _ _ 1 q23) rfl
     have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Sensor.plus m)) (@Cash.Proof.normAtom ℝ q3 q2) q24
     have q26 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q20 q22) q25 (@Cash.Proof.aj ℝ _ _ _)
     have q27 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q28 := Cash.Proof.pre (Sensor.plus m) 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q29 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q30 := Cash.Proof.both _ _ _ _ _ _ _ q27 q29 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q31 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q26 q30) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q33 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q33
     have q35 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sensor.plus m) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
     have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Sensor.plus m)) q34 q35
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
     have q38 := Cash.Proof.mulL _ _ _ _ _ _ q24 q37 (@Cash.Proof.ajs ℝ _ _ _)
     have q39 := Cash.Proof.normMul _ _ _ _ _ q36 (@Cash.Proof.normAtom ℝ q3 q2) q38
     have q40 := Cash.Proof.normSub _ _ _ _ _ q39 (Cash.Proof.normNeg _ _ _ q20 q22) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q41 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q43 := @Cash.Proof.normNeg ℝ _ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q42 (@Cash.Proof.normAtom ℝ q3 q8) q41
     let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
     have q45 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q13)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)) (Cash.Proof.node q44 q42)
     have q46 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q44 q42) q45
     have q47 := @And.left (min q6 q7 ≤ q6) (min q6 q7 ≤ q7 ∧ (min q6 q7 = q6 ∨ min q6 q7 = q7)) (@Cash.Rules.min_rule ℝ q3 q6 q7)
     have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q40 q43 q46) q47
     have q49 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 q13) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q50 := Cash.Proof.both _ _ _ _ _ _ _ q49 q22 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q51 := @Cash.Proof.aj ℝ q3 q42 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
     have q52 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q53 := @Cash.Proof.right0 ℝ _ q44 q42 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) Cash.Proof.z q42 q52 (@Cash.Proof.azl ℝ q3 q42)
     have q54 := @Cash.Proof.azl ℝ q3 (Cash.Proof.node q42 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))
     have q55 := Cash.Proof.both _ _ _ _ _ _ _ q50 (Cash.Proof.left0 _ _ _ _ _ q53 q51) q54
     have q57 := fun (q1 : ¬t + x * q2 ≤ rightH m + Sensor.plus m * q2) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q56 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12
       (Cash.Proof.hadd _ _ _ _ _ q32 q48 q55) (@Cash.Proof.both ℝ _ _ _ q42 _ _ _ _ q41 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q56 :)
     exact Classical.byContradiction q57)
  · rw [← site_core F] at tl
    refine tl.lower_bound (F.slab_cell i) el t fun k hk => ?_
    rw [real_inner_smul_left,F.inner_H]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     let q2 := WithLp.fst k
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q4
     let q6 := (Sensor.plus m - x) * q2 - m.band.a * m.size
     let q7 := (Sensor.minus m - x) * q2 + m.band.b * m.size
     let q8 := min q6 q7
     let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
     have q10 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
     have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q8) q5 q10
     have q12 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q11 (ht _ hk)
     let q13 := Cash.Proof.pre x 1 Cash.Proof.eps
     have q14 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q13)
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
     have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 x) (@Cash.Proof.normAtom ℝ q3 q2) q15
     have q17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q16 (@Cash.Proof.ajs ℝ _ _ _)
     have q18 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre m.size 1 Cash.Proof.eps)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL m.band.b _ _ _ 1 q18) rfl
     have q20 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 m.band.b) (@Cash.Proof.normAtom ℝ q3 m.size) q19
     have q21 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Sensor.minus m) _ _ _ 1 q21) rfl
     have q23 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Sensor.minus m)) (@Cash.Proof.normAtom ℝ q3 q2) q22
     have q24 := Cash.Proof.normAdd _ _ _ _ _ q20 q23 (@Cash.Proof.aj ℝ _ _ _)
     let q25 := Cash.Proof.pre m.band.b 1 (Cash.Proof.pre m.size 1 Cash.Proof.eps)
     have q26 := @Cash.Proof.cLeaf ℝ q3 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q27 := Cash.Proof.pre (Sensor.minus m) 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q28 := @Cash.Proof.cLeaf ℝ q3 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := Cash.Proof.both _ _ _ _ _ _ _ q26 q28 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q30 := Cash.Proof.normSub _ _ _ _ _ q17 (Cash.Proof.normNeg _ _ _ q24 q29) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q32 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 x) q32
     have q34 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Sensor.minus m) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
     have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Sensor.minus m)) q33 q34
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
     have q37 := Cash.Proof.mulL _ _ _ _ _ _ q22 q36 (@Cash.Proof.ajs ℝ _ _ _)
     have q38 := Cash.Proof.normMul _ _ _ _ _ q35 (@Cash.Proof.normAtom ℝ q3 q2) q37
     have q39 := Cash.Proof.normAdd _ _ _ _ _ q38 q20 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q40 := @Cash.Proof.cLeaf ℝ q3 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q42 := @Cash.Proof.normNeg ℝ _ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q41 (@Cash.Proof.normAtom ℝ q3 q8) q40
     let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
     have q44 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q13)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q25)) (Cash.Proof.node q43 q41)
     have q45 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q43 q41) q44
     have q46 := @And.right (min q6 q7 ≤ q6) (min q6 q7 ≤ q7 ∧ (min q6 q7 = q6 ∨ min q6 q7 = q7)) (@Cash.Rules.min_rule ℝ q3 q6 q7)
     have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q39 q42 q45) (And.left q46)
     have q48 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 q13) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q49 := @Cash.Proof.cLeaf ℝ q3 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q50 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q13)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q13)) (Cash.Proof.leaf
       ⟨1, 0, 0⟩ q25) Cash.Proof.z Cash.Proof.z Cash.Proof.z q48 q49 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q51 := @Cash.Proof.aj ℝ q3 q41 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
     have q52 := @Cash.Proof.cLeaf ℝ q3 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q53 := @Cash.Proof.right0 ℝ _ q43 q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) Cash.Proof.z q41 q52 (@Cash.Proof.azl ℝ q3 q41)
     have q54 := @Cash.Proof.azl ℝ q3 (Cash.Proof.node q41 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps)))
     have q55 := Cash.Proof.both _ _ _ _ _ _ _ q50 (Cash.Proof.left0 _ _ _ _ _ q53 q51) q54
     have q57 := fun (q1 : ¬t + x * q2 ≤ leftH m + Sensor.minus m * q2) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q56 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12
       (Cash.Proof.hadd _ _ _ _ _ q31 q47 q55) (@Cash.Proof.both ℝ _ _ _ q41 _ _ _ _ q40 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q56 :)
     exact Classical.byContradiction q57)

end World
end OAI.NumberTheory.RankCircuits.Virtual
