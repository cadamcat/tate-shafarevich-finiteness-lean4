-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Patch
public import OAI.NumberTheory.EllipticRank.IPC.Arm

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

variable {K I : Shape P.g}

lemma loss_nn (w : P.Wallet) (A : Cold P) (n : ℕ) : 0 ≤ w.loss A n := le_max_left ..

lemma fines_nn (w : P.Wallet) (a : Bundle P.W (K.prod I)) (img n) :
    0 ≤ w.fines a img n := by
  unfold fines
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast P.s.G
   let q3 := q2 * (loss w (blueprint a img) n + we a + Scale.dust P.s)
   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q6 := Cash.Proof.pre (we a) 1 Cash.Proof.eps
   have q7 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
   have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (we a)) q5 q7
   have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (@we_nn P (Shape.prod K I) a)
   have q10 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q11 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q10
   have q12 := Grains.Proof.lower _ _ _ q11 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q14 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q15 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q16 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q13 q14) (Grains.Proof.head _ _ _ _ q15)
   have q17 := Grains.Proof.lower _ _ _ q16 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q15))
   have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q15)))
   have q19 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q15)))
   have q20 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q2 _ 64 _ q15)))
   have q21 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q18 q19) (Grains.Proof.head _ _ _ _ q20)
   have q22 := Grains.Proof.pre_pos _ 1 _ q21 Grains.Proof.eps_pos
   let q23 := Scale.H P.s
   have q24 := Cash.Proof.preR q23 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   have q26 := Cash.Proof.hmul _ _ _ _ _ q9 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q25
   have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q5 (@Cash.Proof.azr ℝ _ _)) (@loss_nn P w (blueprint a img) n)
   let q28 := Cash.Proof.pre (loss w (blueprint a img) n) 1 Cash.Proof.eps
   have q29 := Cash.Proof.preR q23 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q28)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 (@Eq.refl Bool true)
   have q31 := Cash.Proof.hmul _ _ _ _ _ q27 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q30
   have q32 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q13 q14) Grains.Proof.eps_pos
   have q33 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q28 q28 1 (@Cash.Proof.epsL ℝ q4 q28)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
   let q35 := Cash.Proof.pre q23⁻¹ 1 Cash.Proof.eps
   have q36 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q35)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
   let q38 := Cash.Proof.pre q2 1 q28
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q40 := Cash.Proof.pre q2 1 q35
   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   have q42 := Cash.Proof.mulR _ _ _ _ _ _ q34 q37 (@Cash.Proof.aj ℝ q4 q39 q41)
   have q43 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
   let q45 := Cash.Proof.pre q2 1 q6
   have q46 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q39 q41) (Cash.Proof.leaf ⟨1, 0, 0⟩ q45)
   have q47 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q4 (we a)) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.mulR _ _ _ _ _ _ q42 q44 q46)
   have q48 := @Cash.Proof.cLeaf ℝ q4 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := @Cash.Proof.cLeaf ℝ q4 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := @Cash.Proof.both ℝ _ q39 q41 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ q40) Cash.Proof.z Cash.Proof.z Cash.Proof.z q49 q50 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q48 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg q3 _ _ q47 q52) (@Cash.Proof.azl ℝ _ _)
   have q55 := Cash.Proof.preR q23 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q35)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q55) (@Eq.refl Bool true)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 q28 _ _ 1 q29) rfl
   let q58 := Cash.Proof.pre q23 1 q28
   let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q58)
   let q60 := Cash.Proof.pre q23 1 q35
   let q61 := Cash.Proof.pre q2 1 q60
   let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
   have q63 := Cash.Proof.mulL _ _ _ _ _ _ q57 q56 (@Cash.Proof.ajs ℝ q4 q59 q62)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q2 q6 _ _ 1 q24) rfl
   let q65 := Cash.Proof.pre q23 1 q6
   let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q65)
   have q67 := @Cash.Proof.ajs ℝ q4 q66 (Cash.Proof.node q62 q59)
   let q69 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q69) rfl
   have q71 := @Cash.Proof.preR ℝ _ q2 q60 Cash.Proof.eps q60 1 (@Cash.Proof.epsR ℝ q4 q60)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 (@Eq.refl Bool true)
   let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
   have q74 := @Cash.Proof.ajs ℝ q4 q73 (Cash.Proof.leaf ⟨1, 0, 0⟩ q61)
   have q75 := Cash.Proof.preL q23 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q35)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q75 rfl
   have q77 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q60) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q78 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q23) (@Cash.Proof.normAtom ℝ q4 (q23⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl) q76 q77
   have q79 := Cash.Proof.heqMul _ _ _ q78 (Cash.Proof.mulL _ _ _ _ _ _ q70 q72 q74)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q69) rfl
   have q82 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q65 q65 1 (@Cash.Proof.epsL ℝ q4 q65)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q82 (@Eq.refl Bool true)
   have q84 := Cash.Proof.mulR _ _ _ _ _ _ q81 q83 (@Cash.Proof.ajs ℝ q4 q73 q66)
   have q85 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q58 q58 1 (@Cash.Proof.epsL ℝ q4 q58)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q85 (@Eq.refl Bool true)
   have q87 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q66 q73) q59
   have q91 := Grains.Proof.pos (⟨1, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have q92 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q94 := fun (q1 : ¬0 ≤ q3) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 (Cash.Proof.negLE _ _ _ q1) :); have q68 := (Cash.Proof.hmul _ _ _ _ _ q54 (Grains.Proof.pos (⟨1, 0, 0⟩) _ q22 rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q64 q63 q67) :); have q80 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q68 q79 (@Cash.Proof.both ℝ _ _ q66 _ q73 q59 _ _ (@Cash.Proof.left0 ℝ _ q62 q59 _ _ q59 (@Cash.Proof.cLeaf ℝ _ q61 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q59)) (@Cash.Proof.aj ℝ _ q66 q73) (@Cash.Proof.aj ℝ _ q59 _)) :); have q88 := (Grains.Proof.reduce Cash.Proof.Kind.gt _ _ _ (Grains.Proof.pos (⟨1, 0, 0⟩) _ q32 rfl) q80
     (Cash.Proof.mulR _ _ _ _ _ _ q84 q86 q87) :); have q89 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q31 q88 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q58 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
     have q90 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q26 q89 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q65 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :);
     have q93 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q90 q91 q92 :); (Cash.Proof.hfalse q93 :)
   exact Classical.byContradiction q94)

/-- A batch press for production of siblings. -/
structure Press (D : Expedition E P) (a : Bundle P.W (K.prod I)) (img : Bool) (n : ℕ) where
  x : D.Draw (.pi fun _ : Fin n => a.slots)
  serial : ℕ
  /-- Reference wallet prices. -/
  market : D.Stage

namespace Press
variable {a : Bundle P.W (K.prod I)} {img : Bool} {n : ℕ}
    (A : D.Press a img n)

def b := A.market.wallet.q.proj a
def score := A.market.wallet.cold (blueprint a img)
def full := A.market.wallet.cold ((blueprint a img).copies n)
def loss := A.market.wallet.loss (blueprint a img) n

def stamp : P.Stamp where
  id := A.serial
  hero := false
  source := none
  rate := if img then A.b else wr a - A.b
  err := A.market.wallet.fines a img n
  nn := fines_nn ..

def port : P.Port := ⟨if img then I else K, A.stamp⟩

def part (x : E.Ω → (K.prod I).Label) : (i : Bool) → (E.Ω → (if i then I else K).Label)
  | false => left x
  | true => right x

variable (i : Fin n)
def src := (A.x.nth i).beam a
def freeze : Exact E.Ω := if img then tap (A.src i) (-1) else tap (right (A.src i)) 1
def out := part (A.src i) img
def tile (d : ℝ := 0) := A.freeze i + tap (A.out i) d
def film := (A.x.nth i).film (blueprint a img)
def tag : D.Tag (.key A.port) := ⟨A.out i,D.y,i⟩
abbrev ticket := (A.tag i).ticket
abbrev one := A.stamp.one (if img then I else K)
def solo : D.Draw A.one.slots := .single (A.tag i)
lemma solo_beam : (A.solo i).beam A.one = A.out i := Draw.solo_beam (A.tag i)

def cut : D.Cut where
  take := A.x.box
  give := Finset.univ.image A.ticket
  prop := ∅
  freeze := ∑ i, A.freeze i

lemma inj : Function.Injective A.ticket :=
  fun _ _ e => Fin.ext (congrArg (fun x => x.tag.num) e)

lemma mem : A.ticket i ∈ A.cut.give :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma mem_iff {y} : y ∈ A.cut.give ↔ ∃ i, A.ticket i = y := by simp [cut]

lemma solo_sub : (A.solo i).box ⊆ A.cut.give := by
  change (Draw.single (A.tag i)).box ⊆ _
  simpa using A.mem i

lemma stock_give : stock A.cut.give (.key A.port) = n := by
  rw [stock, Finset.filter_true_of_mem (by
    intro t m; obtain ⟨j,rfl⟩ := A.mem_iff.mp m; rfl)]
  simp [cut, Finset.card_image_of_injective _ A.inj]

lemma freeze_tray : A.cut.freeze + tray A.cut.give = ∑ i, A.tile i := by
  simp only [cut,tray,Finset.sum_image A.inj.injOn,tile,Finset.sum_add_distrib]
  rfl

lemma fines : A.loss + 5 * we a + P.s.dust ≤ A.stamp.err := by
  change _ ≤ P.s.G * (A.loss + we a + P.s.dust)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
   let q3 : ℝ := Nat.cast P.s.G
   let q4 := q3 * (loss A + we a + Scale.dust P.s)
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q7 := Cash.Proof.pre (we a) 1 Cash.Proof.eps
   have q8 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (we a)) q6 q8
   have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (@we_nn P (Shape.prod K I) a)
   have q11 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have q12 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) q11
   have q13 := Grains.Proof.lower _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have q14 := Grains.Proof.lower _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q15 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q16 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have q17 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16)
   have q18 := Grains.Proof.lower _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q16))
   have q19 := Grains.Proof.lower _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q16)))
   have q20 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q16)))
   have q21 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q16)))
   let q22 := Scale.H P.s
   have q23 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21) 1 1 _ 0 _ _ (Grains.Proof.nil q22) rfl
   let q24 := Cash.Proof.pre q22 1 Cash.Proof.eps
   have q25 := Grains.Proof.step _ _ _ q19 q20 0 0 _ 0 q24 q24 q23 rfl
   have q26 := Grains.Proof.step _ _ _ q18 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q16))) 0 0 _ 0 q24 q24 q25 rfl
   have q27 := Grains.Proof.step _ _ _ q17 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail q3 _ 64 _ q16)) 0 0 _ 0 q24 q24 q26 rfl
   have q28 := Grains.Proof.step _ _ _ (Grains.Proof.lower _ _ _ q14 q15) (Grains.Proof.head _ _ _ _ q16) 0 0 _ 0 q24 q24 q27 rfl
   have q29 := Grains.Proof.step _ _ _ q14 q15 0 1 _ 1 q24 q24 q28 rfl
   let q30 := Cash.Proof.pre q3 1 q24
   have q31 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 q24 q30 q29 rfl
   have q32 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 q24 q30 q31 rfl
   have q33 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.unpack 1000000 _ (@Scale.grain _))) 0 0 _ 1024 q24 q30 q32 rfl
   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   have q35 := Grains.Proof.repay 1000000 1024 13 q24 q30 (Cash.Proof.node q34 (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ q24)) (Grains.Proof.b_one 1000000 rfl) q33 rfl
     (@Cash.Proof.ajs ℝ _ _ _)
   have q36 := @Cash.Proof.hpos ℝ q5 (⟨1, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q5 q30) rfl
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 5, 0⟩)
     (@Cash.Proof.epsR ℝ q5 q24) rfl
   have q39 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q30) (Cash.Proof.leaf ⟨0, 5, 0⟩ q24)
   have q40 := Cash.Proof.hmul _ _ _ _ _ q35 q36 (Cash.Proof.mulL _ _ _ _ _ _ q37 q38 q39)
   have q41 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ q19 q20) (Grains.Proof.head _ _ _ _ q21)
   have q42 := Grains.Proof.pre_pos _ 1 _ q41 Grains.Proof.eps_pos
   have q43 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q14 q15) q42
   have q44 := Grains.Proof.pos (⟨199999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q43 rfl
   have q45 := @Cash.Proof.aLeaf ℝ q5 q30 (⟨1, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨199999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 199999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q46 := @Cash.Proof.aj ℝ q5 q34 (Cash.Proof.leaf ⟨0, 5, 0⟩ q24)
   have q47 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q40 q44 (Cash.Proof.left0 _ _ _ _ _ q45 q46)
   have q48 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q7)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q48) (@Eq.refl Bool true)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) (⟨0, 5, 0⟩) q48 rfl
   let q51 := Cash.Proof.pre q22 1 q7
   let q52 := Cash.Proof.pre q3 1 q51
   have q53 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (Cash.Proof.leaf ⟨0, 5, 0⟩ q51)
   have q54 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q10 q47 (Cash.Proof.mulR _ _ _ _ _ _ q49 q50 q53)
   let q55 := Cash.Proof.pre (loss A) 1 Cash.Proof.eps
   have q56 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q55)
   have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (loss A)) q6 q56
   have q58 := @loss_nn P (Stage.wallet A.market) (blueprint a img) n
   have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 q58
   have q60 := @Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) rfl
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q5 q30) rfl
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩)
     (@Cash.Proof.epsR ℝ q5 q24) rfl
   have q63 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
   have q64 := Cash.Proof.hmul _ _ _ _ _ q35 q60 (Cash.Proof.mulL _ _ _ _ _ _ q61 q62 q63)
   have q65 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q43 rfl
   have q66 := @Cash.Proof.aLeaf ℝ q5 q30 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q67 := @Cash.Proof.aj ℝ q5 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
   have q68 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q64 q65 (Cash.Proof.left0 _ _ _ _ _ q66 q67)
   have q69 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q55)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q69) (@Eq.refl Bool true)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q69 rfl
   let q72 := Cash.Proof.pre q22 1 q55
   let q73 := Cash.Proof.pre q3 1 q72
   have q74 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q73) (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
   have q75 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q59 q68 (Cash.Proof.mulR _ _ _ _ _ _ q70 q71 q74)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
   have q77 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 5) (@Cash.Proof.normAtom ℝ q5 (we a)) q76
   have q78 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) (Cash.Proof.leaf ⟨5, 0, 0⟩ q7)
   have q79 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (loss A)) q77 q78
   have q80 := Cash.Proof.normAdd _ _ _ _ _ q79 (@Cash.Proof.normAtom ℝ q5 (q22⁻¹)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q81 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q55)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
   let q83 := Cash.Proof.pre q22⁻¹ 1 Cash.Proof.eps
   have q84 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q83)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
   let q86 := Cash.Proof.pre q3 1 q55
   let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
   let q88 := Cash.Proof.pre q3 1 q83
   let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ q88
   have q90 := Cash.Proof.mulR _ _ _ _ _ _ q82 q85 (@Cash.Proof.aj ℝ q5 q87 q89)
   have q91 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
   let q93 := Cash.Proof.pre q3 1 q7
   have q94 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q87 q89) (Cash.Proof.leaf ⟨1, 0, 0⟩ q93)
   have q95 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (loss A)) (@Cash.Proof.normAtom ℝ q5 (we a))
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q5 (q22⁻¹)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (Cash.Proof.mulR _ _ _ _ _ _ q90 q92 q94)
   have q96 := @Cash.Proof.cLeaf ℝ q5 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf ℝ q5 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := @Cash.Proof.cLeaf ℝ q5 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q99 := @Cash.Proof.both ℝ _ q87 q89 (Cash.Proof.leaf ⟨0, 1, 0⟩ q86) (Cash.Proof.leaf ⟨0, 1, 0⟩ q88) Cash.Proof.z Cash.Proof.z Cash.Proof.z q97 q98 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q100 := Cash.Proof.both _ _ _ _ _ _ _ q96 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q101 := Cash.Proof.normSub _ _ _ _ _ q80 (Cash.Proof.normNeg q4 _ _ q95 q100) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q48) rfl
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
   have q105 := Cash.Proof.preR q22 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q83)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
   let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
   let q108 := Cash.Proof.pre q22 1 q83
   let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
   have q110 := Cash.Proof.mulL _ _ _ _ _ _ q104 q106 (@Cash.Proof.ajs ℝ q5 q107 q109)
   let q111 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
   have q112 := @Cash.Proof.aj ℝ q5 q111 (Cash.Proof.node q109 q107)
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) q48 rfl
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q69) rfl
   let q115 := Cash.Proof.leaf ⟨5, 0, 0⟩ q51
   let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q73
   have q117 := Cash.Proof.mulL _ _ _ _ _ _ q113 q114 (@Cash.Proof.ajs ℝ q5 q115 q116)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q105) rfl
   let q119 := Cash.Proof.node q116 q115
   let q120 := Cash.Proof.pre q3 1 q108
   have q121 := @Cash.Proof.ajs ℝ q5 q119 (Cash.Proof.leaf ⟨0, 1, 0⟩ q120)
   have q122 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q103 q110 q112) (Cash.Proof.mulL _ _ _ _ _ _ q117 q118 q121) (@Cash.Proof.ajs ℝ _ _ _)
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q108) (@Eq.refl Bool true)
   have q125 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q108)
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q125 rfl
   let q127 := Cash.Proof.leaf ⟨0, 1, 0⟩ q108
   let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
   have q129 := Cash.Proof.mulR _ _ _ _ _ _ q124 q126 (@Cash.Proof.ajs ℝ q5 q127 q128)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   let q131 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 q131) rfl
   have q133 := Cash.Proof.mulR _ _ _ _ _ _ q130 q132 (@Cash.Proof.aj ℝ _ _ _)
   have q134 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q128
   let q135 := Cash.Proof.leaf ⟨0, 1, 0⟩ q131
   have q136 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q128) (Cash.Proof.node q127 q135)
   have q137 := Cash.Proof.both _ _ _ _ _ _ _ q134 (@Cash.Proof.ajs ℝ q5 q135 q127) q136
   have q138 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q83)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 rfl
   have q140 := @Cash.Proof.ajs ℝ q5 q109 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q141 := Grains.Proof.invert q22 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) q109 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q109) (@Cash.Proof.normAtom ℝ q5 q22) (@Cash.Proof.normAtom ℝ q5
     (q22⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ q42 rfl) q139 q140
   have q142 := Cash.Proof.heqMul _ _ _ q141 (Cash.Proof.mulL _ _ _ _ _ _ q133 q129 q137)
   have q143 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q119
   have q144 := @Cash.Proof.cLeaf ℝ q5 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q145 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q120) q119 q128 Cash.Proof.z q119 q144 (@Cash.Proof.azl ℝ q5 q119)
   have q146 := @Cash.Proof.cLeaf ℝ q5 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q147 := Cash.Proof.node q135 q107
   have q148 := Cash.Proof.both _ _ _ _ _ _ _ q146 (@Cash.Proof.ajs ℝ q5 q107 q135) (@Cash.Proof.azl ℝ q5 q147)
   have q149 := Cash.Proof.left1 _ _ _ _ _ q148 (@Cash.Proof.aj ℝ q5 q111 q147)
   have q150 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q119) (Cash.Proof.node q111 q147)
   have q151 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q145 q143) q149 q150
   have q153 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q115
   have q154 := @Cash.Proof.cLeaf ℝ q5 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q155 := @Cash.Proof.right0 ℝ _ q116 q115 (Cash.Proof.leaf ⟨1, 0, 0⟩ q73) Cash.Proof.z q115 q154 (@Cash.Proof.azl ℝ q5 q115)
   have q156 := @Cash.Proof.cLeaf ℝ q5 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q157 := @Cash.Proof.right1 ℝ _ q135 q107 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) Cash.Proof.z q135 q156 (@Cash.Proof.azr ℝ q5 q135)
   have q158 := Cash.Proof.right1 _ _ _ _ _ q157 (@Cash.Proof.aj ℝ q5 q111 q135)
   have q159 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q115) (Cash.Proof.node q111 q135)
   have q160 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q155 q153) q158 q159
   have q163 := Grains.Proof.step _ _ _ q14 q15 0 1 _ 1 _ _ (Grains.Proof.nil q3) rfl
   have q164 := Grains.Proof.step _ _ _ q13 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))) 0 0 _ 32 Cash.Proof.eps q131 q163 rfl
   have q165 := Grains.Proof.step _ _ _ q12 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))) 0 0 _ 1024 Cash.Proof.eps q131 q164 rfl
   have q166 := Grains.Proof.step _ _ _ (Grains.Proof.b_one 1000000 rfl) q11 0 0 _ 1024 Cash.Proof.eps q131 q165 rfl
   let q167 := Cash.Proof.leaf ⟨1, 0, 0⟩ q131
   have q168 := Grains.Proof.repay 1000000 1024 13 Cash.Proof.eps q131 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩ Cash.Proof.eps) q167)
     (Grains.Proof.b_one 1000000 rfl) q166 rfl (@Cash.Proof.aj ℝ _ _ _)
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨0, 1000000000000000000000000000000000000000000000000000000000000000000000000000000, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨0, 1, 0⟩)
     (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (@Cash.Proof.epsR ℝ q5 q131) rfl
   have q171 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩ q131)
   have q172 := Cash.Proof.hmul _ _ _ _ _ q168 q60 (Cash.Proof.mulL _ _ _ _ _ _ q169 q170 q171)
   have q173 := Grains.Proof.pre_pos _ 1 _ (Grains.Proof.lower _ _ _ q14 q15) Grains.Proof.eps_pos
   have q174 := Grains.Proof.pos (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) _ q173 rfl
   have q175 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q167
   have q176 := @Cash.Proof.aLeaf ℝ q5 q131 (⟨1, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩)
     (⟨999999999999999999999999999999999999999999999999999999999999999999999999999999, 0, 999999999999999999999999999999999999999999999999999999999999999999999999999999⟩) (⟨1, 0, 0⟩) rfl
   have q177 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q172 q174 (Cash.Proof.left1 _ _ _ _ _ q176 q175)
   have q178 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q179 := @Cash.Proof.cLeaf ℝ q5 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q180 := Cash.Proof.both _ _ _ _ _ _ _ q178 q179 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q182 := fun (q1 : ¬loss A + 5 * we a + Scale.dust P.s ≤ q4) => have q102 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q101 (@Cash.Proof.negLE ℝ _ _ q4 q1) :); have q123 := (Cash.Proof.hmul _ _ _ _ _ q102 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ q42 rfl) q122 :); have q152 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q123 q142 q151 :); have q161 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q75 q152 q160 :);
     have q162 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q54 q161 (@Cash.Proof.both ℝ _ _ _ _ _ _ q135 _ (@Cash.Proof.right1 ℝ _ _ q115 _ _ _ (@Cash.Proof.cLeaf ℝ _ q51 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.right0 ℝ _ q111 q135 _ _ q135 (@Cash.Proof.cLeaf ℝ _ q52 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q135)) (@Cash.Proof.aj ℝ _ _ q135)) :);
     have q181 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q162 q177 q180 :); (Cash.Proof.hfalse q181 :)
   exact Classical.byContradiction q182)

lemma loss_nn : 0 ≤ A.loss := Expedition.loss_nn ..

variable (T : D.Stage)

lemma foyer : A.cut.foyer T = T.τ := by simp [Cut.foyer,cut]

lemma tape :
    A.cut.tape T = T.base A.x.box + ∑ i, A.tile i := by
  rw [Cut.tape,Cut.hold,add_left_comm,A.freeze_tray]
  rfl

abbrev post := A.cut.post T

lemma step : (A.post T).τ = T.τ.step A.cut.freeze (A.cut.hold T) := by
  rw [← A.foyer T]; rfl

def rest := A.x.panel (blueprint a img) T (Finset.univ.erase i)

structure Fit : Prop where
  model : A.market.Model T
  sub : A.x.box ⊆ T.box
  fresh : ∀ y ∈ T.box, y.slot ≠ .key A.port
  nh : a.l.All fun t => t.stamp.hero = false
  size : (K.prod I).vol ≤ P.s.M
  hn : 2 ≤ n

end Press
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
