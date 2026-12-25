-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Tab
public import OAI.NumberTheory.EllipticRank.IPC.Peel
public import OAI.NumberTheory.EllipticRank.IPC.Reverse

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

def serial : P.W.Slot → ℕ
  | .key t => t.stamp.id
  | .aux _ => 0

def Stage.serial (T : D.Stage) := T.box.sup (fun x => Expedition.serial x.slot) + 1

lemma newer {T : D.Stage} {x} (m : x ∈ T.box) : serial x.slot < T.serial :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun x => serial x.slot) m)

variable {K I : Shape P.g}

def purse (K I : Shape P.g) := P.s.G * P.s.fee (K.prod I).vol

lemma purse_nn : 0 ≤ purse (P := P) K I := by
  unfold purse; (set_option backward.isDefEq.respectTransparency false in
                 let q2 : ℝ := Nat.cast P.s.G
                 let q3 := Shape.vol (Shape.prod K I)
                 have q4 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
                 have q5 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q4
                 have q6 := Grains.Proof.lower _ _ _ q5 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
                 have q7 := Grains.Proof.lower _ _ _ q6 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                 have q8 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                 have q9 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ q7 q8) Grains.Proof.eps_pos
                 let q10 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                 have q11 := @Cash.Proof.certify _ q10 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                   (@Cash.Proof.azr ℝ _ _)) (@Shape.vol_nonneg P.g (Shape.prod K I))
                 have q12 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
                 have q13 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q7 q8) (Grains.Proof.head _ _ _ _ q12)
                 have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q12))
                 have q15 := Grains.Proof.lower _ _ _ q14 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q12)))
                 have q16 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q12)))
                 have q17 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q12)))
                 have q18 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q15 q16) (Grains.Proof.head _ _ _ _ q17)
                 have q19 := Grains.Proof.pre_pos _ 1 _ q18 Grains.Proof.eps_pos
                 let q20 := Cash.Proof.pre q3 1 Cash.Proof.eps
                 let q21 := Scale.H P.s
                 have q22 := Cash.Proof.preR q21 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q20)
                 have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                 have q24 := Cash.Proof.hmul _ _ _ _ _ q11 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q23
                 have q25 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q7 q8) Grains.Proof.eps_pos
                 let q26 := q2 ^ 64
                 let q27 := Cash.Proof.pre q26⁻¹ 1 Cash.Proof.eps
                 have q28 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q27)
                 have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
                 have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q3) (@Cash.Proof.normAtom ℝ q10 (q26⁻¹)) q29
                 have q31 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (q21⁻¹)) (Eq.trans (@Cash.Rules.div_rule ℝ q10 q3 q26) q30) (@Cash.Proof.aj ℝ _ _ _)
                 let q32 := Cash.Proof.pre q21⁻¹ 1 Cash.Proof.eps
                 have q33 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q32)
                 have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                 let q35 := Cash.Proof.pre q3 1 q27
                 have q36 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q35)
                 have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 (@Eq.refl Bool true)
                 let q38 := Cash.Proof.pre q2 1 q32
                 let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
                 let q40 := Cash.Proof.pre q2 1 q35
                 let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                 have q42 := Cash.Proof.mulR _ _ _ _ _ _ q34 q37 (@Cash.Proof.ajs ℝ q10 q39 q41)
                 have q43 := Cash.Proof.normMul _ (Scale.dust P.s + q3 / q26) _ _ _ (@Cash.Proof.normAtom ℝ q10 q2) q31 q42
                 have q44 := @Cash.Proof.cLeaf ℝ q10 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q45 := @Cash.Proof.cLeaf ℝ q10 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q46 := @Cash.Proof.both ℝ _ q41 q39 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q45 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
                 have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q10) (Cash.Proof.normNeg _ _ _ q43 q46) (@Cash.Proof.azl ℝ _ _)
                 have q49 := @Cash.Proof.preB ℝ _ q2 q35 Cash.Proof.eps q35 1 64 (@Cash.Proof.epsR ℝ q10 q35)
                 have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 (@Eq.refl Bool true)
                 have q51 := Cash.Proof.preB q2 _ _ _ 1 64 (@Cash.Proof.epsR ℝ q10 q32)
                 have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q51 rfl
                 let q53 := Cash.Proof.pre q2 65 q35
                 have q54 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q53) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 65 q32))
                 have q56 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                 have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                 have q58 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q2 _ (@Cash.Proof.normAtom ℝ q10 q2)) q57
                 have q59 := Cash.Proof.preB q2 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                 have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
                 have q61 := Cash.Proof.preB q2 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                 have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                 have q63 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q58 q60) q62
                 have q64 := Cash.Proof.preB q2 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                 have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                 have q66 := Cash.Proof.preB q2 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                 have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                 have q68 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q63 q65) q67
                 have q69 := Cash.Proof.preB q2 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                 have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                 have q71 := Cash.Proof.preL q2 _ _ _ 64 (@Cash.Proof.epsL ℝ q10 q27)
                 have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                 have q73 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 64 q27)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                 have q74 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q68 q70) (@Cash.Proof.normAtom ℝ q10 (q26⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q9 rfl) q72 q73
                 have q75 := @Cash.Proof.preR ℝ _ q3 q27 Cash.Proof.eps q27 1 (@Cash.Proof.epsR ℝ q10 q27)
                 have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q2 q27 q20 q35 64 1 q75) (@Eq.refl Bool true)
                 let q77 := Cash.Proof.pre q2 1 q20
                 have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q10 q77) (@Eq.refl Bool true)
                 have q79 := @Cash.Proof.aj ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q77) (Cash.Proof.leaf ⟨1, 0, 0⟩ q53)
                 have q80 := Cash.Proof.heqMul _ _ _ q74 (Cash.Proof.mulL _ _ _ _ _ _ q78 q76 q79)
                 have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 q20 _ _ 1 q22) rfl
                 have q83 := Cash.Proof.preR q21 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q32)
                 have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 65 q83) (@Eq.refl Bool true)
                 let q85 := Cash.Proof.pre q21 1 q20
                 let q86 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q85)
                 let q87 := Cash.Proof.pre q21 1 q32
                 let q88 := Cash.Proof.pre q2 65 q87
                 have q89 := @Cash.Proof.ajs ℝ q10 q86 (Cash.Proof.leaf ⟨0, 1, 0⟩ q88)
                 have q91 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre q2 65 Cash.Proof.eps)
                 have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
                 have q93 := @Cash.Proof.preR ℝ _ q2 q87 Cash.Proof.eps q87 65 (@Cash.Proof.epsR ℝ q10 q87)
                 have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 (@Eq.refl Bool true)
                 let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 65 Cash.Proof.eps)
                 have q96 := @Cash.Proof.ajs ℝ q10 q95 (Cash.Proof.leaf ⟨1, 0, 0⟩ q88)
                 have q97 := Cash.Proof.preL q21 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q32)
                 have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
                 have q99 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q87) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                 have q100 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q21) (@Cash.Proof.normAtom ℝ q10 (q21⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl) q98 q99
                 have q101 := Cash.Proof.heqMul _ _ _ q100 (Cash.Proof.mulL _ _ _ _ _ _ q92 q94 q96)
                 have q103 := Cash.Proof.preB q2 _ _ _ 1 64 (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps)
                 have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q103 rfl
                 have q105 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q85 q85 1 (@Cash.Proof.epsL ℝ q10 q85)
                 have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q105 (@Eq.refl Bool true)
                 have q107 := Cash.Proof.mulR _ _ _ _ _ _ q104 q106 (@Cash.Proof.ajs ℝ q10 q95 q86)
                 have q110 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre q2 64 Cash.Proof.eps)
                 have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q110 rfl
                 have q113 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
                 have q114 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q116 := fun (q1 : ¬0 ≤ q2 * Scale.fee P.s q3) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q47 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q55 := (Cash.Proof.hmul _ _ _ _ _ q48 (Grains.Proof.pos
                   (⟨1, 0, 0⟩) _ q9 rfl) (Cash.Proof.mulL _ _ _ _ _ _ q50 q52 q54) :); have q81 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q55 q80 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                   (@Cash.Proof.cLeaf ℝ _ q53 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q90 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q81 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q19 rfl)
                   (Cash.Proof.mulL _ _ _ _ _ _ q82 q84 q89) :); have q102 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q90 q101 (@Cash.Proof.both ℝ _ _ q86 _ q95 _ _ _ (@Cash.Proof.cLeaf ℝ _ q88 _ _ (@Eq.refl Bool true))
                   (@Cash.Proof.aj ℝ _ q86 q95) (@Cash.Proof.azl ℝ _ _)) :); have q108 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q25 rfl) q102 q107 :);
                   have q109 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q24 q108 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q85 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
                   have q112 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q9 rfl) q109 q111 :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q112 q113 q114) :)
                 exact Classical.byContradiction q116)

/-- An armed split execution. -/
structure Arm (D : Expedition E P) (a : Bundle P.W (K.prod I)) where
  serial : ℕ
  x : D.Draw a.slots
  f : E.Seat D.machine.fuel
  p : E.Seat (D.machine.dummy I)

namespace Arm

variable {a : Bundle P.W (K.prod I)} (A : D.Arm a)

def stamp : P.Stamp where
  id := A.serial
  hero := true
  source := none
  rate := wr a
  err := we a + purse (P := P) K I
  nn := add_nonneg (we_nn _) purse_nn

def port : P.Port := ⟨K.prod I, A.stamp⟩

def src := A.x.beam a
def img := right A.src
def y := D.machine.T A.f I A.img
def z := D.machine.T A.f I A.p.sym
def out := zip (left A.src) A.y

def head : D.Tag (.key A.port) := ⟨A.out,D.y,0⟩

def m (D : Expedition E P) := D.machine.delay * (-1)

def cut : D.Cut where
  take := A.x.box
  give := {A.head.ticket}
  prop := {A.f.root, A.p.root}
  freeze := tap A.img + tap A.f.sym (m D) + tap A.p.sym 1 + tap A.z 1

@[simp] lemma tray_give (d) : tray A.cut.give d = tap A.out d := tray_singleton _ _

variable (T : D.Stage)

/-- Additional terms in prices versus reading the image alone. -/
def dues (D : Expedition E P) (I : Shape P.g) := m D * E.rate D.machine.fuel + 2 * I.vol

def deck := T.foot + tap A.f.sym + tap A.p.sym

def spark := T.τ.H T.foot A.img

structure Loaded : Prop where
  R : D.Ready
  g : T.Sound
  sub : A.x.box ⊆ T.box
  fresh : ∀ x ∈ T.box, x.slot ≠ .key A.port
  dis : Disjoint T.τ.roots A.cut.prop
  ne : A.f.root ≠ A.p.root
  size : (K.prod I).vol ≤ P.s.H/4

namespace Loaded

variable {A T}

lemma load (R : D.Ready) (g : T.Sound) (x : D.Draw a.slots) (u : x.box ⊆ T.box)
    (s : (K.prod I).vol ≤ P.s.H/4) :
    ∃ A : D.Arm a, A.Loaded T ∧ A.x = x := by
  obtain ⟨f,j⟩ := Seat.exists_fresh D.machine.fuel T.τ.roots
  obtain ⟨p,k⟩ := Seat.exists_fresh (D.machine.dummy I) (insert f.root T.τ.roots)
  rw [Finset.mem_insert,not_or] at k

  refine ⟨⟨T.serial,x,f,p⟩,⟨R,g,u,?_,by simp [cut,j,k.2],Ne.symm k.1,s⟩,rfl⟩
  exact fun _ n e => (newer n).ne (congrArg Expedition.serial e)

variable (h : A.Loaded T)
include h

lemma type_src : D.machine.Typed _ A.src := A.x.typed_beam a h.R h.g.toSafe h.sub
lemma type_img : D.machine.Typed _ A.img := typed_right h.R h.type_src
lemma type_p : D.machine.Typed I A.p.sym := h.R.works.dummy_typed I _
lemma type_y : D.machine.Typed I A.y := h.R.works.translate _ _ _ h.type_img
lemma type_out : D.machine.Typed _ A.out := h.R.typed_zip (typed_left h.R h.type_src) h.type_y

lemma live_y (τ : E.Trace) : τ.Live (tap A.img + tap A.f.sym) A.y :=
  h.R.works.known _ _ _ h.type_img _
lemma live_z (τ : E.Trace) : τ.Live (tap A.p.sym + tap A.f.sym) A.z :=
  h.R.works.known _ _ _ h.type_p _

lemma props : rootsTest A.cut.prop 0 = tap A.f.root.sym + tap A.p.root.sym := by
  simp only [cut]
  rw [rootsTest_insert (by simpa using h.ne),rootsTest_singleton]

lemma feasible : A.cut.Feasible T where
  take := h.sub
  sep := by
    intro x k _ l
    cases Finset.mem_singleton.mp l
    exact h.fresh x k
  owned := by
    intro x k
    cases Finset.mem_singleton.mp k
    exact Port.not_native_of_source (t := A.port) rfl
  typed := by
    intro x k
    cases Finset.mem_singleton.mp k
    exact h.type_out

  sites := by
    rw [show sites A.cut.give = _ from sites_singleton A.head.ticket,Finset.singleton_subset_iff]
    exact A.cut.roots T h.g.y
  dis := h.dis
  ht := by simp [cut,h.ne,h.R.works.fuel_ht,h.R.works.dummy_ht]
  out := by
    rw [h.props,tray_give]
    suffices k : (A.cut.foyer T).Knows (A.cut.freeze + tap A.out)
        (tap A.src + (tap A.f.sym + tap A.p.sym)) from
      k.up (add_le_add (A.x.tray_to_beam a 0)
        (add_le_add (A.f.from_root _) (A.p.from_root _)))
    let B := tap A.src + (tap A.f.sym + tap A.p.sym)
    have s : (A.cut.foyer T).Live B A.src := .le Test.fst_le
    have l : (A.cut.foyer T).Live B A.f.sym := .le (by unfold B; (set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.f))
                                                                  exact Test.subright (tap (src A)) (Test.subleft (tap (Seat.sym A.p)) q1)))
    have r : (A.cut.foyer T).Live B A.p.sym := .le (by unfold B; (set_option backward.isDefEq.respectTransparency false in
                                                                  have q1 := @le_refl (Exact (Ω E)) Test.instPreorder (tap (Seat.sym A.p))
                                                                  exact Test.subright (tap (src A)) (Test.subright (tap (Seat.sym A.f)) q1)))
    exact .add
      (.add (.add (.add (live_right s) (Live.tap l _)) (Live.tap r _))
        (Live.tap ((h.live_z _).trans (.add r l)) _))
      (live_zip (live_left s) ((h.live_y _).trans (.add (live_right s) l)))
  recover := by
    rw [h.props,tray_give]
    apply Knows.blind
    simp only [cut,Test.add_stamp,tap,Test.exact_stamp,tray_stamp]
    exact Test.both ((A.x.beam_to_tray a 0).trans (tap_zip
        (of_zip_left A.y Test.snd_le) (by change tap A.img ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                                                 have q1 := @le_refl (Test plain (Ω E)) Test.instPreorder (Test.exact 0 (img A))
                                                                 have q2 := Test.subleft (Test.exact 0 (Seat.sym A.p)) (Test.subleft (Test.exact 0 (Seat.sym A.f)) q1)
                                                                 exact Test.subleft (Test.exact 0 (out A)) (Test.subleft (Test.exact 0 (z A)) q2)))))
      (Test.both ((A.f.to_root _).trans (by (set_option backward.isDefEq.respectTransparency false in
                                             have q1 := @le_refl (Test plain (Ω E)) Test.instPreorder (Test.exact 0 (Seat.sym A.f))
                                             have q2 := Test.subleft (Test.exact 0 (Seat.sym A.p)) (Test.subright (Test.exact 0 (img A)) q1)
                                             exact Test.subleft (Test.exact 0 (out A)) (Test.subleft (Test.exact 0 (z A)) q2)))) (
                                                    (A.p.to_root _).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                                               have q1 := @le_refl (Test plain (Ω E)) Test.instPreorder (Test.exact 0 (Seat.sym A.p))
                                                                               have q2 := Test.subright (Test.exact 0 (img A) + Test.exact 0 (Seat.sym A.f)) q1
                                                                               exact Test.subleft (Test.exact 0 (out A)) (Test.subleft (Test.exact 0 (z A)) q2)))))

lemma stable (π : E.Perm)
    (fix : ∀ x ∈ A.cut.take, x.sig ∘ π.act = x.sig)
    (e : Set.EqOn π.root id A.cut.prop) :
    A.cut.freeze.pull π.act = A.cut.freeze ∧
     (∀ x ∈ A.cut.give, x.sig ∘ π.act = x.sig) := by
  have f := A.f.perm_of_root π A.f (e (by simp [cut]))
  have fs : A.f.sym ∘ π.act = A.f.sym := congrArg Seat.sym f
  have ps : A.p.sym ∘ π.act = A.p.sym :=
    congrArg Seat.sym (A.p.perm_of_root π A.p (e (by simp [cut])))
  have s : A.src ∘ π.act = A.src :=
    Draw.read_pull (c := a.ctx) (fun i => fix _ (A.x.mem i))
  have i : A.img ∘ π.act = A.img := congrArg right s
  have j : A.y ∘ π.act = A.y := by rw [y,← h.R.works.symmetry π _ _ _ h.type_img,f,i]
  have k : A.z ∘ π.act = A.z := by rw [z,← h.R.works.symmetry π _ _ _ h.type_p,f,ps]
  constructor
  · simp [cut,tap,i,fs,ps,k]
  intro x m
  cases Finset.mem_singleton.mp m
  change zip (left (A.src ∘ π.act)) (A.y ∘ π.act) = _
  rw [s,j]; rfl

lemma reload {U} (g : U.Sound) (f : A.cut.Feasible U) : A.Loaded U where
  R := h.R
  g := g
  sub := f.take
  dis := f.dis
  ne := h.ne
  size := h.size
  fresh _ n := f.sep _ n A.head.ticket (Finset.mem_singleton_self _)

end Loaded
end Arm
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
