-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Run
public import OAI.NumberTheory.EllipticRank.Gate.Move.Machine
public import OAI.NumberTheory.EllipticRank.Gate.Song.Band
public import OAI.NumberTheory.EllipticRank.IPC.Expedition

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

open Housing

/-- Fixed microphone shared by gates. -/
abbrev horn (t : Script) (r : Shard) : t.Mic r := ⟨0⟩
abbrev y (t : Script) (r : Shard) := (horn t r).root

def fix (a : t.stock.Table) := if Gate t.stock a then a else 0

lemma fixed (a : t.stock.Table) : Gate t.stock (fix a) := by
  unfold fix
  split
  · assumption
  · constructor <;> simp

abbrev GateSeat (t : Script) (r : Shard) := (t.sourcePile r).Seat

abbrev Seat (s : (t.cat r).Slot) := Player r (q.cast.packet s)

def duplex (a : t.stock.Table) (x : GateSeat t r) : t.Ω r → (t.Pair r).Label :=
  fun w i => (x.note w i,t.wave (horn t r) (fix a) x.note w i)

/-- Primitive issue: plain signal, or (for gate) decorate the
register input with wave output. -/
def issue : (s : (t.cat r).Slot) → q.Seat s → t.Ω r → (t.cat r).Sym s
  | .key (.mark (.gate a)) => duplex a
  | _ => fun x => x.note

lemma plain {s} (p : t.plain r s) (x : q.Seat s) : q.issue s x = x.note := by
  match s with
  | .key (.mark (.mask _)) => rfl
  | .key (.mark (.gate _)) => exact False.elim p
  | .key (.win _) => rfl
  | .key (.nil _) => rfl
  | .aux _ => rfl

lemma loud {s} (p : ¬ t.plain r s) : ∃ a, s = .key (.mark (.gate a)) := by
  unfold Script.plain at p
  split at p
  · exact ⟨_,rfl⟩
  · exact (p trivial).elim

lemma loud_key {k} (p : ¬ t.plain r (.key k)) : ∃ a, k = .mark (.gate a) :=
  (loud p).imp fun _ e => by injection e

abbrev pal (m : q.cast.Meets) := q.cast.palette m

/-- IPC expedition. -/
def trip (m) : Expedition (t.lab r) (q.pal m) where
  machine := t.machine r
  place := ⟨Subtype.val, Subtype.val_injective⟩
  ports_eq _ := rfl
  y := y t r
  leak := t.leak
  Base _ := _
  raw s := Kit.st (q.cast.packet s).desk.2
  issue := q.issue

lemma issue_typed (k x) :
    t.Tune ((t.cat r).shape k) (q.issue (.key k) x) := by
  by_cases p : t.plain r (.key k)
  · rw [q.plain p]; exact x.tune (q.supplier k).tone
  obtain ⟨a,rfl⟩ := loud_key p
  change GateSeat t r at x
  exact x.tuned.prod (x.tuned.wave (a := fix a) (horn t r))

lemma perm_note {A} {p : t.Packet A} (x : Player r p) (π : (t.lab r).Perm) :
    Player.note (p := p) (x.perm π) = x.note ∘ π.act :=
  congrArg (p.signal ∘ ·) (x.sym_perm π)

lemma issue_perm (π : (t.lab r).Perm) (h : π.root (y t r) = y t r) (s) (x : q.Seat s) :
    q.issue s (x.perm π) = q.issue s x ∘ π.act := by
  by_cases p : t.plain r s
  · rw [q.plain p,q.plain p]
    exact perm_note x π
  obtain ⟨a,rfl⟩ := loud p
  change GateSeat t r at x
  change duplex a (x.perm π) = duplex a x ∘ _
  have e : (horn t r).perm π = horn t r := Env.Seat.root_injective h
  have l := wave_perm (horn t r) (a := fix a) (f := x.note) π
  rw [e] at l
  unfold duplex
  rw [perm_note x π,l]
  rfl

lemma issue_raw (s) (x : q.Seat s) : ∃ r, x.sym = r ∘ q.issue s x := by
  by_cases p : t.plain r s
  · rw [q.plain p]
    have : Nonempty (t.P.flow.Sym (q.cast.packet s).desk) := ⟨x.sym (Classical.ofNonempty)⟩
    exact ⟨Function.invFun (q.cast.packet s).signal,funext fun _ => (Function.leftInverse_invFun (q.cast.packet s).inj _).symm⟩
  obtain ⟨a,rfl⟩ := loud p
  exact ⟨fun z i => (z i).1,rfl⟩

lemma leak_nn (t : Script) : 0 ≤ t.leak := by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               let q3 := t.toDial
                                               let q4 := q3.n
                                               have q5 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q2 q4)
                                               let q7 := Inv.Scale.H q3.I
                                               let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                               let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                               let q11 := q3.eps
                                               let q12 := q3.s
                                               let q13 := Cash.Proof.pre q12 20 Cash.Proof.eps
                                               let q14 := Cash.Proof.pre q11 1 q13
                                               have q15 := And.right (And.right (And.right (And.right (Dial.geo q3))))
                                               have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q11 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q11) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.right (And.right q15))
                                               have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q12 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q12) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (And.right (Dial.geo q3)))
                                               have q24 := fun (q21 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                 (@Cash.Proof.preB ℝ _ q12 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 1 1 _ (Cash.L.packD _ _ q22) (Cash.L.packD _ _ q22) q21 rfl
                                               have q26 := fun (q20 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                 (@Cash.Proof.preB ℝ _ q12 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q24) (Cash.L.refute _ _ q24) q20 rfl
                                               have q28 := fun (q19 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 5 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                 (@Cash.Proof.preB ℝ _ q12 _ _ _ 4 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ 1 _ (Cash.L.refute _ _ q26) (Cash.L.packD _ _ q22) q19 rfl
                                               have q30 := fun (q18 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 10 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                 (@Cash.Proof.preB ℝ _ q12 _ _ _ 5 5 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q28) (Cash.L.refute _ _ q28) q18 rfl
                                               have q32 := fun (q17 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q13 _ _ _ (@Cash.Proof.preB ℝ _ q12 _ _ _ 10 10
                                                 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q30) (Cash.L.refute _ _ q30) q17 rfl
                                               have q34 := fun (q10 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q13 q14 _ _ _ (@Cash.Proof.preL ℝ _ q11 _ q13 q13 1
                                                 (@Cash.Proof.epsL ℝ _ q13)) rfl) 1 _ _ (Cash.L.packD _ _ q16) (Cash.L.refute _ _ q32) q10 rfl
                                               have q35 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 q12)
                                               have q36 := Cash.Proof.preB q12 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                               have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                                               have q38 := Cash.Proof.preB q12 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                               have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                                               have q40 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q35 q37) q39
                                               have q41 := Cash.Proof.preB q12 _ _ _ 4 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                               have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                                               have q43 := Cash.Proof.powSucc _ _ _ _ _ q40 (@Cash.Proof.normAtom ℝ q2 q12) q42
                                               have q44 := Cash.Proof.preB q12 _ _ _ 5 5 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                               have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                               have q46 := Cash.Proof.preB q12 _ _ _ 10 10 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                               have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                               have q48 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q43 q45) q47
                                               have q49 := Cash.Proof.preL q11 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q13)
                                               have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 (@Eq.refl Bool true)
                                               have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q11) q48 q50
                                               have q52 := @Cash.Proof.preL ℝ _ q7 Cash.Proof.eps q14 q14 1 (@Cash.Proof.epsL ℝ q2 q14)
                                               have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
                                               have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q7) q51 q53
                                               let q55 := Cash.Proof.pre q7 1 q14
                                               have q56 := @Cash.Proof.cLeaf ℝ q2 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q54 q56) (@Cash.Proof.azl ℝ _ _)
                                               have q59 := @Cash.Proof.cLeaf ℝ q2 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q62 := And.right (And.right (And.right (And.right (Dial.pay q3))))
                                               let q63 : ℝ := Cash.Proof.pre (Nat.cast q4) 1 Cash.Proof.eps
                                               have q64 := @Cash.Proof.cLeaf ℝ q2 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast q4)) q64
                                               have q66 := @Cash.Proof.aj ℝ q2 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63)
                                               have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q7) q65 q66
                                               have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 (And.left (And.right q62))
                                               have q69 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q70 := @Cash.Proof.cLeaf ℝ q2 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                                               have q72 := @Cash.Proof.both ℝ _ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q71 Cash.Proof.z Cash.Proof.z Cash.Proof.z q69 q70 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                               have q73 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q74 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q71 q9 Cash.Proof.z q71 q73 (@Cash.Proof.azl ℝ q2 q71)
                                               let q75 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                                               have q76 := @Cash.Proof.cLeaf ℝ q2 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               let q77 := Cash.Proof.pre (Cash.L.Lg q71) 1 Cash.Proof.eps
                                               have q78 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q77)
                                               have q79 := @Cash.Proof.cLeaf ℝ q2 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q80 := @Cash.Proof.cLeaf ℝ q2 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q81 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.leaf ⟨0, 1, 0⟩ q77) (Cash.Proof.leaf ⟨0, 1, 0⟩ q75) (Cash.Proof.leaf
                                                 ⟨1, 0, 0⟩ q77) Cash.Proof.z Cash.Proof.z Cash.Proof.z q79 q80 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                               have q82 := @Cash.L.topD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.leaf ⟨0, 1, 0⟩ q77))
                                               have q84 := fun (q1 : ¬0 ≤ Stage.leak t.toStage) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q57 (Cash.Proof.negLE _ _ _ q1) :); have q61 := (fun (q6 : Cash.L.D q9 5) =>
                                                 Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q8 _ _ _ _ _ (@Cash.Proof.preL ℝ _ q7 _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ 2 q6 (Cash.L.refute _ _ q34) (Cash.L.negD _ _ 1 q59
                                                 (Cash.L.packD _ _ q58)) rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q71) (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q9) q74
                                                                                    (Cash.Proof.left0 _ _ _ _ _ q76 q78) 5 _ 6 7 (Cash.L.packD _ _ q5) (Cash.L.refute _ _ q61) (Cash.L.negD _ _ 5 q72 (Cash.L.packD _ _ q68))
                                                                                    (Cash.L.negD _ _ _ q81 q82) (@Eq.refl Bool true) :)
                                               exact Classical.byContradiction q84)

lemma issue_fee (s) (x : q.Seat s) (d e : ℝ) (τ : (t.lab r).Trace) :
    τ.May (tap (q.issue s x) d) (tap x.sym d + tap (y t r).sym e)
      (|d-e| * t.leak) := by
  by_cases p : t.plain r s
  · rw [q.plain p]
    exact (May.le ((x.from_sym d).trans Test.fst_le)).mono (mul_nonneg (abs_nonneg _) (leak_nn t))
  obtain ⟨a,rfl⟩ := loud p
  change GateSeat t r at x
  change τ.May (tap (duplex a x) d) (tap x.sym d + _) _
  have i := (May.le Test.fst_le).add (wave_fee (horn t r) x.tuned (fixed a) d e τ)
  rw [zero_add] at i
  refine (i.up (add_le_add (x.from_sym _) ((horn t r).from_root _))).down ?_
  simp only [tap,Test.exact_le]
  intro u v h
  exact funext fun _ => Prod.ext (congrFun (h.eq Test.fst_le) _) (congrFun (h.eq Test.snd_le) _)

lemma issue_live (s) (x : q.Seat s) (τ : (t.lab r).Trace) :
    τ.Live (tap x.sym + tap (y t r).sym) (q.issue s x) := by
  by_cases p : t.plain r s
  · rw [q.plain p]
    exact .le ((x.from_sym _).trans Test.fst_le)
  obtain ⟨a,rfl⟩ := loud p
  change GateSeat t r at x
  have l : τ.Live (tap x.sym + tap (y t r).sym) x.note :=
    .le ((x.from_sym _).trans Test.fst_le)
  exact (l.pair (wave_live (a := fix a) (horn t r) x.tuned l
    (.le (((horn t r).from_root _).trans Test.snd_le)))).map
    (fun z i => (z.1 i,z.2 i))
