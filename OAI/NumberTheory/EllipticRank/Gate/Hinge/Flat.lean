-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Lesson.Triangle
public import OAI.NumberTheory.EllipticRank.Gate.Hinge.Turn
public import OAI.NumberTheory.EllipticRank.Gate.Move.Free
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Part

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
variable {t : Theater} {r : Shard} {a b : Shape (t.g r)}

lemma launch (s : Spirit (t.space r)) {D}
    (x : (t.clean r D).Track a) (g : t.Motor r) (m : g.root ∉ D)
    (small : a.vol ≤ t.I.H^2) :
    x.H ≤ H₀ (D ∪ {g.root}) (t.pass g a x.sig) + 2*(a.vol/t.N) := by
  apply (pass_high g s small x.tune (good_roots ..) x.live m).trans
  unfold H₀
  have d : Disjoint D {g.root} := by simpa
  have w := g.add_good (good_roots D 0) m 0
  have y := pass_live g x.tune (x.live.enlarge_left {g.root} _) (.le Test.snd_le)
  rw [start_enlarge] at w y ⊢
  have eq : rootsTest (D ∪ {g.root}) 0 = _ :=
    (rootsTest_union d 0).trans (congrArg _ (rootsTest_singleton _ _))
  exact add_le_add
    (H_congr w (good_roots ..) y
      (.le (by rw [eq]; exact add_le_add le_rfl (g.from_root _)))
      (.le (by rw [eq]; exact add_le_add le_rfl (g.to_root _)))).le le_rfl

namespace Pile
open Flow (Deck)

lemma display_sum (p : Pile t r a) (x y : p.Seat) (n : x.root ≠ y.root) :
    Display ({x.root} ∪ {y.root}) (x.note + y.note) (p.pile + p.pile) := by
  exact (x.display.pair y.display (by simpa)).push (fun z => z.1+z.2)

set_option maxHeartbeats 4000000 in
/-- Strict absorption gives coarser ordinary low doubling via
translator transfer and triangle. -/
lemma Steady.flat {p : Pile t r a} (h : p.Steady (t.I.dust^8))
    (s : Spirit (t.space r)) (small : a.vol ≤ t.I.H^2) :
    p.Flat := by
  let x : p.Seat := ⟨0⟩
  obtain ⟨y,d⟩ := Seat.fresh p {x.root}
  have xy : x.root ≠ y.root := Ne.symm (by simpa using d)
  let D : Finset _ := {x.root} ∪ {y.root}
  obtain ⟨g,m⟩ := LEX.Env.Seat.exists_fresh (t.refinery r) D
  let B := D ∪ {g.root}
  obtain ⟨z,n⟩ := Seat.fresh p B
  have xD : x.root ∈ D := by simp [D]
  have yD : y.root ∈ D := by simp [D]
  have xB : x.root ∈ B := Finset.subset_union_left xD
  have yB : y.root ∈ B := Finset.subset_union_left yD
  have gB : g.root ∈ B := by simp [B]
  let G := gears g gB
  let X := x.sing xB
  let Y := y.sing yB
  have t0 := z.over.triangle (by simpa) (G.go X).live (G.go Y).live
  let C := {z.root} ∪ B
  have inc : B ⊆ C := Finset.subset_union_right
  have k : z.root ∈ C := by simp [C]
  have x0 := h.rate x z g (inc xB) k (inc gB) (ne_of_mem_of_not_mem xB n)
    (ne_of_mem_of_not_mem xD m) (ne_of_mem_of_not_mem gB n).symm true
  have y0 := h.rate y z g (inc yB) k (inc gB) (ne_of_mem_of_not_mem yB n)
    (ne_of_mem_of_not_mem yD m) (ne_of_mem_of_not_mem gB n).symm false
  have a0 : (G.go (X+Y)).H ≤ p.e + 2*t.I.dust^8 := by
    apply (Track.change_le (G.go_add X Y)).trans
    rw [z.H] at t0
    apply (t0.trans (sub_le_sub (add_le_add x0 y0) le_rfl)).trans
    change (_+_)-p.e ≤ _
    exact le_of_eq (by ring)
  have a1 := launch s (x.sing xD + y.sing yD) g m small
  change H₀ D (x.note+y.note) ≤ (G.go (X+Y)).H + _ at a1
  rw [(p.display_sum x y xy).price] at a1
  rw [Flat,Deck.defect,sub_div, ← p.e_eq]
  have b : 2*t.I.dust^8 + 2*(a.vol/t.N) ≤ t.I.dust^4 + a.vol/t.I.G^100 := by
    exact add_le_add (by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q3 := t.toDial
                          let q4 := q3.I
                          let q5 := Inv.Scale.dust q4 ^ 8
                          let q6 := Inv.Scale.dust q4 ^ 4
                          let q8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          let q9 := Inv.Scale.H q4
                          let q10 := q9⁻¹
                          let q11 := Cash.Proof.pre q10 8 Cash.Proof.eps
                          let q12 := Cash.Proof.leaf ⟨2, 0, 0⟩ q11
                          let q13 := Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps
                          let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                          let q15 := Cash.Proof.pre q10 4 Cash.Proof.eps
                          let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
                          let q17 := Cash.Proof.pre (Cash.L.Lg q16) 1 Cash.Proof.eps
                          let q18 := Cash.Proof.node q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                          have q20 := Cash.Proof.preB q10 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                          have q22 := Cash.Proof.preB q10 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                          let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                          have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) rfl
                          have q28 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powDouble ℝ _ q10 1 _ _ (@Cash.Proof.normPowOne ℝ _ q10 _ (@Cash.Proof.normAtom ℝ _ q10)) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q10 _ _ _ 1 1
                            (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)) rfl)) q23
                          have q29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q11) rfl
                          have q30 := Cash.Proof.normMul _ q5 _ _ _ (@Cash.Proof.normNat ℝ q8 2) (@Cash.Proof.powDouble ℝ _ q10 4 q16 q25 q28 q21) q29
                          have q31 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q32 := @Cash.Proof.normNeg ℝ _ q6 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q28 q31
                          have q33 := @Cash.Proof.aj ℝ q8 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                          have q35 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) rfl
                          have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q15) (@Eq.refl Bool true)
                          have q37 := @Cash.Proof.aj ℝ q8 q25 (Cash.Proof.leaf ⟨0, 1, 1⟩ q15)
                          have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q15) rfl
                          have q40 := @Cash.Proof.mulL ℝ _ q25 (Cash.Proof.leaf ⟨0, 1, 1⟩ q15) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) q26 q39 q33
                          have q42 := @Cash.Proof.cLeaf ℝ q8 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q43 := @Cash.Proof.left1 ℝ _ q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) q16 Cash.Proof.z q12 q42 (@Cash.Proof.azr ℝ q8 q12)
                          have q44 := @Cash.Proof.cLeaf ℝ q8 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q45 := Cash.Proof.left1 _ _ _ _ _ q44 (@Cash.Proof.azr ℝ q8 q14)
                          have q50 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q26 (@Cash.L.topD ℝ q8 q25)
                          have q54 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
                          have q55 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                          have q56 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q57 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                          have q58 := Cash.L.log2Upper _ _ q55 (Cash.Proof.left1 _ _ _ _ _ q56 q57)
                          have q59 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                          have q60 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                          have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q60 rfl
                          have q62 := Cash.Proof.mulL _ _ _ _ _ _ q59 q61 (@Cash.Proof.aj ℝ _ _ _)
                          have q63 := Cash.L.posScaleD _ _ _ 1 q54 q62 (Cash.L.packD _ _ q58)
                          have q64 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q63
                          have q65 := @Cash.Proof.hpos ℝ q8 (⟨10944120191860654394701144320303, 0, 892849999999⟩) rfl
                          have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10944120191860654394701144320303, 0, 892849999999⟩) (⟨10944120191860654394701144320303, 0, 892849999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                          have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨10944120191860654394701144320303, 0, 892849999999⟩) (⟨0, 315780554253149447080674, 17856⟩) q60 rfl
                          have q68 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj ℝ _ _ _)
                          let q69 : ℝ := Nat.cast q4.G
                          let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 156 Cash.Proof.eps)
                          let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 312 Cash.Proof.eps)
                          have q72 := Cash.Proof.preB q69 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                          let q74 := Cash.Proof.pre (Cash.L.Lg q70) 1 Cash.Proof.eps
                          have q75 := @Cash.Proof.aLeaf ℝ q8 q74 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q76 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q77 := Cash.Proof.pre (Cash.L.Lg q71) 1 Cash.Proof.eps
                          let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                          have q79 := Cash.Proof.left1 _ _ _ _ _ q76 (@Cash.Proof.azr ℝ q8 q78)
                          have q80 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q70) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q71) q73 q75 q79
                          have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280000, 0, 0⟩) (⟨1280000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q77) (@Eq.refl Bool true)
                          have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1280000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ q8 q74) (@Eq.refl Bool true)
                          let q83 := Cash.Proof.leaf ⟨1280000, 0, 0⟩ q77
                          let q84 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ q74
                          have q85 := Cash.Proof.mulL _ _ _ _ _ _ q81 q82 (@Cash.Proof.aj ℝ q8 q83 q84)
                          have q86 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q80)) q85
                          have q87 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q64 q65 q68) q86 (@Cash.Proof.both ℝ _ _ _ q83 q84 _ _ _ (@Cash.Proof.aj ℝ _ _ q83) (@Cash.Proof.ajs ℝ _ _ q84)
                            (@Cash.Proof.aj ℝ _ _ _))
                          let q88 : ℝ := Nat.cast q3.N
                          let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 1250 Cash.Proof.eps)
                          let q90 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 2500 Cash.Proof.eps)
                          have q91 := Cash.Proof.preB q88 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                          let q93 := Cash.Proof.pre (Cash.L.Lg q89) 1 Cash.Proof.eps
                          have q94 := @Cash.Proof.aLeaf ℝ q8 q93 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q95 := @Cash.Proof.cLeaf ℝ q8 q93 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q96 := Cash.Proof.pre (Cash.L.Lg q90) 1 Cash.Proof.eps
                          let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ q96
                          have q98 := Cash.Proof.left1 _ _ _ _ _ q95 (@Cash.Proof.azr ℝ q8 q97)
                          have q99 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q89) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q90) q92 q94 q98
                          have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q96) (@Eq.refl Bool true)
                          have q101 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q8 q93) (@Eq.refl Bool true)
                          let q102 := Cash.Proof.leaf ⟨16, 0, 0⟩ q96
                          let q103 := Cash.Proof.leaf ⟨0, 32, 0⟩ q93
                          have q104 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj ℝ q8 q102 q103)
                          have q105 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q99)) q104
                          have q106 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q87 q105 (@Cash.Proof.right0 ℝ _ q102 q103 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ q102 _ _ (@Cash.Proof.aj ℝ _ _ q102) (@Cash.Proof.aj ℝ _ _ _))
                            (@Cash.Proof.aj ℝ _ _ q103))
                          let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 2 Cash.Proof.eps)
                          let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 4 Cash.Proof.eps)
                          have q109 := Cash.Proof.preB q88 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q109 rfl
                          let q111 := Cash.Proof.pre (Cash.L.Lg q107) 1 Cash.Proof.eps
                          have q112 := @Cash.Proof.aLeaf ℝ q8 q111 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q113 := @Cash.Proof.cLeaf ℝ q8 q111 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q114 := Cash.Proof.pre (Cash.L.Lg q108) 1 Cash.Proof.eps
                          let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q114
                          have q116 := Cash.Proof.left1 _ _ _ _ _ q113 (@Cash.Proof.azr ℝ q8 q115)
                          have q117 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q107) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q108) q110 q112 q116
                          have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8192, 0, 0⟩) (⟨8192, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q114) (@Eq.refl Bool true)
                          have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8192, 0, 0⟩) (⟨0, 16384, 0⟩) (@Cash.Proof.epsR ℝ q8 q111) (@Eq.refl Bool true)
                          let q120 := Cash.Proof.leaf ⟨8192, 0, 0⟩ q114
                          let q121 := Cash.Proof.leaf ⟨0, 16384, 0⟩ q111
                          have q122 := Cash.Proof.mulL _ _ _ _ _ _ q118 q119 (@Cash.Proof.aj ℝ q8 q120 q121)
                          have q123 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q117)) q122
                          let q124 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10944120191860654394701144320303, 0, 892849999999⟩ Cash.Proof.eps) q83) q102
                          let q125 := Cash.Proof.node q124 q120
                          have q126 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q124 q120) (@Cash.Proof.aj ℝ q8 q125 q121)
                          let q127 := Cash.Proof.node q125 q121
                          let q128 := Cash.Proof.node q84 (Cash.Proof.leaf ⟨0, 315780554253149447080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q129 := Cash.Proof.left0 _ _ _ _ _ q126 (@Cash.Proof.aj ℝ q8 q127 q128)
                          have q130 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q127 q128) q103
                          have q131 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q106 q123 (Cash.Proof.left0 _ _ _ _ _ q129 q130)
                          let q132 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 9 Cash.Proof.eps)
                          let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 18 Cash.Proof.eps)
                          have q134 := Cash.Proof.preB q69 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
                          let q136 := Cash.Proof.pre (Cash.L.Lg q132) 1 Cash.Proof.eps
                          have q137 := @Cash.Proof.aLeaf ℝ q8 q136 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q138 := @Cash.Proof.cLeaf ℝ q8 q136 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q139 := Cash.Proof.pre (Cash.L.Lg q133) 1 Cash.Proof.eps
                          let q140 := Cash.Proof.leaf ⟨1, 0, 0⟩ q139
                          have q141 := Cash.Proof.left1 _ _ _ _ _ q138 (@Cash.Proof.azr ℝ q8 q140)
                          have q142 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q132) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q133) q135 q137 q141
                          have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20480000, 0, 0⟩) (⟨20480000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q139) (@Eq.refl Bool true)
                          have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20480000, 0, 0⟩) (⟨0, 40960000, 0⟩) (@Cash.Proof.epsR ℝ q8 q136) (@Eq.refl Bool true)
                          let q145 := Cash.Proof.leaf ⟨20480000, 0, 0⟩ q139
                          let q146 := Cash.Proof.leaf ⟨0, 40960000, 0⟩ q136
                          have q147 := Cash.Proof.mulL _ _ _ _ _ _ q143 q144 (@Cash.Proof.aj ℝ q8 q145 q146)
                          have q148 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q142)) q147
                          have q149 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                          have q150 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                          have q151 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q150 rfl
                          have q152 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                          have q153 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q152 (@Eq.refl Bool true)
                          have q154 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                          have q155 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q156 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q55 q149 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨15625, 0, 0⟩) rfl) q151 q153 (Cash.Proof.left1 _ _ _ _ _ q154 q155) (@Eq.refl Bool true)
                          have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q60 rfl
                          have q158 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                          have q159 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q158 (@Eq.refl Bool true)
                          have q160 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre
                            (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q161 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q159 q157 q160) (Cash.L.packD _ _ q156)
                          have q162 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩
                            (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q161
                          have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨12800000000, 0, 0⟩) (⟨0, 3184332800000000, 17856⟩) q60 rfl
                          have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12800000000, 0, 0⟩) (⟨12800000000, 0, 0⟩) q158 rfl
                          have q165 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3184332800000000, 17856⟩
                            (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q166 := Cash.Proof.hmul _ _ _ _ _ q162 (@Cash.Proof.hpos ℝ q8 (⟨12800000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q164 q163 q165)
                          have q167 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q148 q166 (@Cash.Proof.left0 ℝ _ q145 q146 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ q145 _ _ (@Cash.Proof.aj ℝ _ q145 _) (@Cash.Proof.aj ℝ _ _ _))
                            (@Cash.Proof.aj ℝ _ _ q146))
                          let q168 := Cash.Proof.pre q88 1 Cash.Proof.eps
                          let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ q168
                          have q170 := Cash.Proof.preB q88 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
                          let q172 := Cash.Proof.pre (Cash.L.Lg q169) 1 Cash.Proof.eps
                          have q173 := @Cash.Proof.aLeaf ℝ q8 q172 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q174 := @Cash.Proof.cLeaf ℝ q8 q172 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q175 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q111)
                          have q176 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q169) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q107) q171 q173 (Cash.Proof.left1 _ _ _ _ _ q174 q175)
                          have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16384, 0, 0⟩) (⟨16384, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q111) rfl
                          have q178 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16384, 0, 0⟩) (⟨0, 32768, 0⟩) (@Cash.Proof.epsR ℝ q8 q172) (@Eq.refl Bool true)
                          let q179 := Cash.Proof.leaf ⟨16384, 0, 0⟩ q111
                          let q180 := Cash.Proof.leaf ⟨0, 32768, 0⟩ q172
                          have q181 := Cash.Proof.mulL _ _ _ _ _ _ q177 q178 (@Cash.Proof.aj ℝ q8 q179 q180)
                          have q182 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q176)) q181
                          let q183 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 9 Cash.Proof.eps)
                          let q184 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 18 Cash.Proof.eps)
                          have q185 := Cash.Proof.preB q88 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q185 rfl
                          let q187 := Cash.Proof.pre (Cash.L.Lg q183) 1 Cash.Proof.eps
                          have q188 := @Cash.Proof.aLeaf ℝ q8 q187 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q189 := @Cash.Proof.cLeaf ℝ q8 q187 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q190 := Cash.Proof.pre (Cash.L.Lg q184) 1 Cash.Proof.eps
                          let q191 := Cash.Proof.leaf ⟨1, 0, 0⟩ q190
                          have q192 := Cash.Proof.left1 _ _ _ _ _ q189 (@Cash.Proof.azr ℝ q8 q191)
                          have q193 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q183) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q184) q186 q188 q192
                          have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q190) (@Eq.refl Bool true)
                          have q195 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q8 q187) (@Eq.refl Bool true)
                          let q196 := Cash.Proof.leaf ⟨2048, 0, 0⟩ q190
                          let q197 := Cash.Proof.leaf ⟨0, 4096, 0⟩ q187
                          have q198 := Cash.Proof.mulL _ _ _ _ _ _ q194 q195 (@Cash.Proof.aj ℝ q8 q196 q197)
                          have q199 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q193)) q198
                          have q200 := Cash.Proof.hadd _ _ _ _ _ q182 q199 (@Cash.Proof.right0 ℝ _ q196 q197 _ _ _ (@Cash.Proof.left0 ℝ _ q179 q180 q196 _ _ (@Cash.Proof.aj ℝ _ q179 q196) (@Cash.Proof.aj ℝ _ _ q180))
                            (@Cash.Proof.aj ℝ _ _ q197))
                          let q202 : ℝ := Cash.Proof.pre (Nat.cast q3.n) 1 Cash.Proof.eps
                          let q203 := Cash.Proof.leaf ⟨1, 0, 0⟩ q202
                          let q204 := Cash.Proof.pre (Cash.L.Lg q203) 1 Cash.Proof.eps
                          let q205 := Cash.Proof.leaf ⟨1, 0, 0⟩ q204
                          let q206 := Cash.Proof.pre q88 10000 Cash.Proof.eps
                          let q207 := Cash.Proof.leaf ⟨1, 0, 0⟩ q206
                          let q208 := Cash.Proof.pre (Cash.L.Lg q207) 1 Cash.Proof.eps
                          let q209 := Cash.Proof.node q205 (Cash.Proof.leaf ⟨0, 1, 0⟩ q208)
                          let q212 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 5000 Cash.Proof.eps)
                          let q216 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 625 Cash.Proof.eps)
                          let q218 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 624 Cash.Proof.eps)
                          let q220 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 312 Cash.Proof.eps)
                          let q222 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 156 Cash.Proof.eps)
                          let q224 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 78 Cash.Proof.eps)
                          let q226 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 39 Cash.Proof.eps)
                          let q228 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 38 Cash.Proof.eps)
                          let q230 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 19 Cash.Proof.eps)
                          let q234 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q88 8 Cash.Proof.eps)
                          let q239 := Cash.Proof.pre q69 10000 Cash.Proof.eps
                          let q240 := Cash.Proof.leaf ⟨1, 0, 0⟩ q239
                          let q242 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 5000 Cash.Proof.eps)
                          let q244 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 2500 Cash.Proof.eps)
                          let q246 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 1250 Cash.Proof.eps)
                          let q248 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 625 Cash.Proof.eps)
                          let q250 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 624 Cash.Proof.eps)
                          let q254 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 78 Cash.Proof.eps)
                          let q256 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 39 Cash.Proof.eps)
                          let q258 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 38 Cash.Proof.eps)
                          let q260 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 19 Cash.Proof.eps)
                          let q264 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 8 Cash.Proof.eps)
                          let q266 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 4 Cash.Proof.eps)
                          let q268 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q69 2 Cash.Proof.eps)
                          let q270 := Cash.Proof.pre q69 1 Cash.Proof.eps
                          let q271 := Cash.Proof.leaf ⟨1, 0, 0⟩ q270
                          let q273 := q4.L
                          let q274 := Cash.Proof.pre q273 32 Cash.Proof.eps
                          let q275 := Cash.Proof.leaf ⟨1, 0, 0⟩ q274
                          let q277 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q273 16 Cash.Proof.eps)
                          let q279 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q273 8 Cash.Proof.eps)
                          let q281 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q273 4 Cash.Proof.eps)
                          let q283 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q273 2 Cash.Proof.eps)
                          let q285 := Cash.Proof.pre q273 1 Cash.Proof.eps
                          let q286 := Cash.Proof.leaf ⟨1, 0, 0⟩ q285
                          have q287 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                          have q288 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                          have q289 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                          have q290 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                          have q291 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                          have q292 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q293 := Cash.L.assemble _ _ _ _ _ _ q55 q55 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q291 q292
                          have q294 := Cash.L.assemble _ _ _ _ _ _ q293 q55 (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q289 q290
                          have q295 := Cash.L.assemble _ _ _ _ _ _ q294 q294 (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl) q287 q288
                          have q296 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                          have q297 := Cash.L.assemble _ _ _ _ _ _ q295 q149 (@Cash.Proof.hpos ℝ q8 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨15625, 0, 0⟩) rfl) q296 (@Cash.Proof.ajs ℝ _ _ _)
                          have q298 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                          have q299 := Cash.Proof.left0 _ _ _ _ _ q298 (@Cash.Proof.azl ℝ q8 q286)
                          have q300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                          have q301 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl)
                          have q302 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1000000, 0, 0⟩) rfl) q300 q301
                          have q303 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                          have q304 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 1000000) q303
                          have q305 := @Cash.Proof.ajs ℝ q8 q286 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                          have q306 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q273) q304 q305
                          have q307 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q306 (And.left (Dial.pay q3))
                          have q308 := @Cash.Proof.cLeaf ℝ q8 q285 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q309 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q286 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q285) Cash.Proof.z Cash.Proof.z Cash.Proof.z q298 q308 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q310 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                          have q311 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q8 q285) (@Eq.refl Bool true)
                          have q312 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q285)
                          have q313 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q310 q311 q312) (Cash.L.negD _ _ 5 q309 (Cash.L.packD _ _ q307))
                          have q314 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q315 := @Cash.Proof.cLeaf ℝ q8 q285 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                          have q316 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q285) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                            ⟨1, 0, 999999⟩ q285) Cash.Proof.z Cash.Proof.z Cash.Proof.z q314 q315 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q317 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                          have q318 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q285) rfl
                          have q319 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q286
                          have q320 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q285) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                            ⟨0, 1000000, 0⟩ Cash.Proof.eps) q286 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q286) q317 q318 q319
                          have q321 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q8 (⟨1000000, 0, 0⟩) rfl) q320 (Cash.L.negD _ _ _ q316 q313)
                          have q322 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                          have q323 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          let q324 := Cash.Proof.pre (Cash.L.Lg q286) 1 Cash.Proof.eps
                          have q325 := @Cash.Proof.cLeaf ℝ q8 q324 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q326 := Cash.Proof.both _ _ _ _ _ _ _ q323 q325 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q327 := Cash.Proof.both _ _ _ _ _ _ _ q326 q322 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          let q328 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q324))
                            (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q329 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                          have q330 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q331 := Cash.Proof.leaf ⟨1, 0, 0⟩ q324
                          have q332 := Cash.Proof.left0 _ _ _ _ _ q330 (@Cash.Proof.azl ℝ q8 q331)
                          have q333 := Cash.Proof.both _ _ _ _ _ _ _ q332 q329 (@Cash.Proof.azr ℝ q8 q331)
                          have q335 := fun (q284 : Cash.L.D q286 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q286) q297 q299 q333 _ _ _ 7 q284 q302 q321 (Cash.L.negD _ _ _ q327
                            (@Cash.L.topD ℝ q8 q328)) (@Eq.refl Bool true)
                          have q336 := Cash.Proof.preB q273 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q337 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q336 rfl
                          have q339 := fun (q282 : Cash.L.D q283 6) => Cash.L.Product.conflict _ _ _ q337 _ _ _ (Cash.L.refute _ _ q335) (Cash.L.refute _ _ q335) q282 (@Eq.refl Bool true)
                          have q340 := Cash.Proof.preB q273 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q340 rfl
                          have q343 := fun (q280 : Cash.L.D q281 6) => Cash.L.Product.conflict _ _ _ q341 _ _ _ (Cash.L.refute _ _ q339) (Cash.L.refute _ _ q339) q280 (@Eq.refl Bool true)
                          have q344 := Cash.Proof.preB q273 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q344 rfl
                          have q347 := fun (q278 : Cash.L.D q279 6) => Cash.L.Product.conflict _ _ _ q345 _ _ _ (Cash.L.refute _ _ q343) (Cash.L.refute _ _ q343) q278 (@Eq.refl Bool true)
                          have q348 := Cash.Proof.preB q273 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q349 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q348 rfl
                          have q351 := fun (q276 : Cash.L.D q277 6) => Cash.L.Product.conflict _ _ _ q349 _ _ _ (Cash.L.refute _ _ q347) (Cash.L.refute _ _ q347) q276 (@Eq.refl Bool true)
                          have q352 := Cash.Proof.preB q273 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q353 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q352 rfl
                          have q355 := fun (q272 : Cash.L.D q275 6) => Cash.L.Product.conflict _ _ _ q353 _ _ _ (Cash.L.refute _ _ q351) (Cash.L.refute _ _ q351) q272 (@Eq.refl Bool true)
                          have q356 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q8 q273)
                          have q357 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q356 q337) q341
                          have q358 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q357 q345) q349
                          have q359 := @Cash.Proof.cLeaf ℝ q8 q274 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q360 := @Cash.Proof.normNeg ℝ _ (q273 ^ 32 :) q275 (Cash.Proof.leaf ⟨0, 1, 0⟩ q274) (Cash.Proof.powDouble _ _ _ _ q358 q353) q359
                          have q361 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q69) q360 (@Cash.Proof.ajs ℝ _ q271 _)
                          have q362 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q361 (And.left (And.right (Dial.pay q3)))
                          have q363 := @Cash.Proof.cLeaf ℝ q8 q274 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q364 := @Cash.Proof.cLeaf ℝ q8 q270 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q365 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q274) q271 q275 (Cash.Proof.leaf ⟨0, 1, 0⟩ q270) Cash.Proof.z Cash.Proof.z Cash.Proof.z q363 q364 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q366 := @Cash.Proof.cLeaf ℝ q8 q270 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q367 := @Cash.Proof.both ℝ _ q275 (Cash.Proof.leaf ⟨0, 1, 0⟩ q270) (Cash.Proof.leaf ⟨0, 1, 0⟩ q274) q271 Cash.Proof.z Cash.Proof.z Cash.Proof.z q359 q366 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q368 := Cash.L.negD _ _ 6 q367 (Cash.L.negD _ _ 5 q365 (Cash.L.packD _ _ q362))
                          have q369 := Cash.Proof.left0 _ _ _ _ _ q363 (@Cash.Proof.azl ℝ q8 q271)
                          let q370 := Cash.Proof.pre (Cash.L.Lg q275) 1 Cash.Proof.eps
                          have q371 := @Cash.Proof.cLeaf ℝ q8 q370 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q372 := Cash.Proof.pre (Cash.L.Lg q271) 1 Cash.Proof.eps
                          let q373 := Cash.Proof.leaf ⟨1, 0, 0⟩ q372
                          have q374 := Cash.Proof.left0 _ _ _ _ _ q371 (@Cash.Proof.azl ℝ q8 q373)
                          have q375 := @Cash.Proof.cLeaf ℝ q8 q370 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q376 := @Cash.Proof.cLeaf ℝ q8 q372 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q377 := Cash.Proof.both _ _ _ _ _ _ _ q375 q376 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          let q378 := Cash.Proof.leaf ⟨1, 0, 0⟩ q370
                          let q379 := Cash.Proof.leaf ⟨0, 1, 0⟩ q372
                          let q380 := Cash.Proof.node q378 q379
                          have q382 := fun (q269 : Cash.L.D q271 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q271) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q275) q369 q374 _ _ 5 7 q269
                            (Cash.L.refute _ _ q355) q368 (Cash.L.negD _ _ _ q377 (@Cash.L.topD ℝ q8 q380)) (@Eq.refl Bool true)
                          have q383 := Cash.Proof.preB q69 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q383 rfl
                          have q386 := fun (q267 : Cash.L.D q268 6) => Cash.L.Product.conflict _ _ _ q384 _ _ _ (Cash.L.refute _ _ q382) (Cash.L.refute _ _ q382) q267 (@Eq.refl Bool true)
                          have q387 := Cash.Proof.preB q69 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q388 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q387 rfl
                          have q390 := fun (q265 : Cash.L.D q266 6) => Cash.L.Product.conflict _ _ _ q388 _ _ _ (Cash.L.refute _ _ q386) (Cash.L.refute _ _ q386) q265 (@Eq.refl Bool true)
                          have q391 := Cash.Proof.preB q69 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q391 rfl
                          have q394 := fun (q263 : Cash.L.D q264 6) => Cash.L.Product.conflict _ _ _ q392 _ _ _ (Cash.L.refute _ _ q390) (Cash.L.refute _ _ q390) q263 (@Eq.refl Bool true)
                          have q395 := Cash.Proof.preB q69 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q395 rfl
                          have q398 := fun (q262 : Cash.L.D q132 6) => Cash.L.Product.conflict _ _ _ q396 _ _ _ (Cash.L.refute _ _ q394) (Cash.L.refute _ _ q382) q262 (@Eq.refl Bool true)
                          have q400 := fun (q261 : Cash.L.D q133 6) => Cash.L.Product.conflict _ _ _ q135 _ _ _ (Cash.L.refute _ _ q398) (Cash.L.refute _ _ q398) q261 rfl
                          have q401 := Cash.Proof.preB q69 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q402 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q401 rfl
                          have q404 := fun (q259 : Cash.L.D q260 6) => Cash.L.Product.conflict _ _ _ q402 _ _ _ (Cash.L.refute _ _ q400) (Cash.L.refute _ _ q382) q259 (@Eq.refl Bool true)
                          have q405 := Cash.Proof.preB q69 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q406 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q405 rfl
                          have q408 := fun (q257 : Cash.L.D q258 6) => Cash.L.Product.conflict _ _ _ q406 _ _ _ (Cash.L.refute _ _ q404) (Cash.L.refute _ _ q404) q257 (@Eq.refl Bool true)
                          have q409 := Cash.Proof.preB q69 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q409 rfl
                          have q412 := fun (q255 : Cash.L.D q256 6) => Cash.L.Product.conflict _ _ _ q410 _ _ _ (Cash.L.refute _ _ q408) (Cash.L.refute _ _ q382) q255 (@Eq.refl Bool true)
                          have q413 := Cash.Proof.preB q69 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q414 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q413 rfl
                          have q416 := fun (q253 : Cash.L.D q254 6) => Cash.L.Product.conflict _ _ _ q414 _ _ _ (Cash.L.refute _ _ q412) (Cash.L.refute _ _ q412) q253 (@Eq.refl Bool true)
                          have q417 := Cash.Proof.preB q69 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q418 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q417 rfl
                          have q420 := fun (q252 : Cash.L.D q70 6) => Cash.L.Product.conflict _ _ _ q418 _ _ _ (Cash.L.refute _ _ q416) (Cash.L.refute _ _ q416) q252 (@Eq.refl Bool true)
                          have q422 := fun (q251 : Cash.L.D q71 6) => Cash.L.Product.conflict _ _ _ q73 _ _ _ (Cash.L.refute _ _ q420) (Cash.L.refute _ _ q420) q251 rfl
                          have q423 := Cash.Proof.preB q69 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q424 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q423 rfl
                          have q426 := fun (q249 : Cash.L.D q250 6) => Cash.L.Product.conflict _ _ _ q424 _ _ _ (Cash.L.refute _ _ q422) (Cash.L.refute _ _ q422) q249 (@Eq.refl Bool true)
                          have q427 := Cash.Proof.preB q69 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q428 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q427 rfl
                          have q430 := fun (q247 : Cash.L.D q248 6) => Cash.L.Product.conflict _ _ _ q428 _ _ _ (Cash.L.refute _ _ q426) (Cash.L.refute _ _ q382) q247 (@Eq.refl Bool true)
                          have q431 := Cash.Proof.preB q69 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q432 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q431 rfl
                          have q434 := fun (q245 : Cash.L.D q246 6) => Cash.L.Product.conflict _ _ _ q432 _ _ _ (Cash.L.refute _ _ q430) (Cash.L.refute _ _ q430) q245 (@Eq.refl Bool true)
                          have q435 := Cash.Proof.preB q69 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q436 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q435 rfl
                          have q438 := fun (q243 : Cash.L.D q244 6) => Cash.L.Product.conflict _ _ _ q436 _ _ _ (Cash.L.refute _ _ q434) (Cash.L.refute _ _ q434) q243 (@Eq.refl Bool true)
                          have q439 := Cash.Proof.preB q69 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q440 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q439 rfl
                          have q442 := fun (q241 : Cash.L.D q242 6) => Cash.L.Product.conflict _ _ _ q440 _ _ _ (Cash.L.refute _ _ q438) (Cash.L.refute _ _ q438) q241 (@Eq.refl Bool true)
                          have q443 := Cash.Proof.preB q69 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q444 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q443 rfl
                          have q446 := fun (q238 : Cash.L.D q240 6) => Cash.L.Product.conflict _ _ _ q444 _ _ _ (Cash.L.refute _ _ q442) (Cash.L.refute _ _ q442) q238 (@Eq.refl Bool true)
                          have q447 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q8 q69)
                          have q448 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q447 q384) q388
                          have q449 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q448 q392) (@Cash.Proof.normAtom ℝ q8 q69) q396
                          have q450 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q449 q135) (@Cash.Proof.normAtom ℝ q8 q69) q402
                          have q451 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q450 q406) (@Cash.Proof.normAtom ℝ q8 q69) q410
                          have q452 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q451 q414) q418
                          have q453 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q452 q73) q424
                          have q454 := Cash.Proof.powSucc _ _ _ _ _ q453 (@Cash.Proof.normAtom ℝ q8 q69) q428
                          have q455 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q454 q432) q436
                          have q456 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q455 q440) q444
                          have q457 := @Cash.Proof.cLeaf ℝ q8 q239 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q458 := @Cash.Proof.normNeg ℝ _ (q69 ^ 10000 :) q240 (Cash.Proof.leaf ⟨0, 1, 0⟩ q239) q456 q457
                          have q459 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q88) q458 (@Cash.Proof.ajs ℝ _ q169 _)
                          have q460 := And.left (And.right (And.right (And.right (Dial.pay q3))))
                          have q461 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q459 q460
                          have q462 := @Cash.Proof.cLeaf ℝ q8 q239 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q463 := @Cash.Proof.cLeaf ℝ q8 q168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q464 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q239) q169 q240 (Cash.Proof.leaf ⟨0, 1, 0⟩ q168) Cash.Proof.z Cash.Proof.z Cash.Proof.z q462 q463 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q465 := @Cash.Proof.cLeaf ℝ q8 q168 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q466 := @Cash.Proof.both ℝ _ q240 (Cash.Proof.leaf ⟨0, 1, 0⟩ q168) (Cash.Proof.leaf ⟨0, 1, 0⟩ q239) q169 Cash.Proof.z Cash.Proof.z Cash.Proof.z q457 q465 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q467 := Cash.L.negD _ _ 6 q466 (Cash.L.negD _ _ 5 q464 (Cash.L.packD _ _ q461))
                          have q468 := Cash.Proof.left0 _ _ _ _ _ q462 (@Cash.Proof.azl ℝ q8 q169)
                          let q469 := Cash.Proof.pre (Cash.L.Lg q240) 1 Cash.Proof.eps
                          have q470 := @Cash.Proof.cLeaf ℝ q8 q469 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q471 := Cash.Proof.leaf ⟨1, 0, 0⟩ q172
                          have q472 := Cash.Proof.left1 _ _ _ _ _ q470 (@Cash.Proof.azr ℝ q8 q471)
                          let q473 := Cash.Proof.node q471 (Cash.Proof.leaf ⟨0, 1, 0⟩ q469)
                          have q475 := fun (q237 : Cash.L.D q169 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q169) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q240) q468 q472 _ _ 5 _ q237
                            (Cash.L.refute _ _ q446) q467 (@Cash.L.topD ℝ q8 q473) (@Eq.refl Bool true)
                          have q477 := fun (q236 : Cash.L.D q107 6) => Cash.L.Product.conflict _ _ _ q171 _ _ _ (Cash.L.refute _ _ q475) (Cash.L.refute _ _ q475) q236 rfl
                          have q479 := fun (q235 : Cash.L.D q108 6) => Cash.L.Product.conflict _ _ _ q110 _ _ _ (Cash.L.refute _ _ q477) (Cash.L.refute _ _ q477) q235 rfl
                          have q480 := Cash.Proof.preB q88 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q481 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q480 rfl
                          have q483 := fun (q233 : Cash.L.D q234 6) => Cash.L.Product.conflict _ _ _ q481 _ _ _ (Cash.L.refute _ _ q479) (Cash.L.refute _ _ q479) q233 (@Eq.refl Bool true)
                          have q484 := Cash.Proof.preB q88 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q485 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q484 rfl
                          have q487 := fun (q232 : Cash.L.D q183 6) => Cash.L.Product.conflict _ _ _ q485 _ _ _ (Cash.L.refute _ _ q483) (Cash.L.refute _ _ q475) q232 (@Eq.refl Bool true)
                          have q489 := fun (q231 : Cash.L.D q184 6) => Cash.L.Product.conflict _ _ _ q186 _ _ _ (Cash.L.refute _ _ q487) (Cash.L.refute _ _ q487) q231 rfl
                          have q490 := Cash.Proof.preB q88 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q491 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q490 rfl
                          have q493 := fun (q229 : Cash.L.D q230 6) => Cash.L.Product.conflict _ _ _ q491 _ _ _ (Cash.L.refute _ _ q489) (Cash.L.refute _ _ q475) q229 (@Eq.refl Bool true)
                          have q494 := Cash.Proof.preB q88 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q495 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q494 rfl
                          have q497 := fun (q227 : Cash.L.D q228 6) => Cash.L.Product.conflict _ _ _ q495 _ _ _ (Cash.L.refute _ _ q493) (Cash.L.refute _ _ q493) q227 (@Eq.refl Bool true)
                          have q498 := Cash.Proof.preB q88 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q499 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q498 rfl
                          have q501 := fun (q225 : Cash.L.D q226 6) => Cash.L.Product.conflict _ _ _ q499 _ _ _ (Cash.L.refute _ _ q497) (Cash.L.refute _ _ q475) q225 (@Eq.refl Bool true)
                          have q502 := Cash.Proof.preB q88 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q503 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q502 rfl
                          have q505 := fun (q223 : Cash.L.D q224 6) => Cash.L.Product.conflict _ _ _ q503 _ _ _ (Cash.L.refute _ _ q501) (Cash.L.refute _ _ q501) q223 (@Eq.refl Bool true)
                          have q506 := Cash.Proof.preB q88 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q507 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q506 rfl
                          have q509 := fun (q221 : Cash.L.D q222 6) => Cash.L.Product.conflict _ _ _ q507 _ _ _ (Cash.L.refute _ _ q505) (Cash.L.refute _ _ q505) q221 (@Eq.refl Bool true)
                          have q510 := Cash.Proof.preB q88 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q511 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q510 rfl
                          have q513 := fun (q219 : Cash.L.D q220 6) => Cash.L.Product.conflict _ _ _ q511 _ _ _ (Cash.L.refute _ _ q509) (Cash.L.refute _ _ q509) q219 (@Eq.refl Bool true)
                          have q514 := Cash.Proof.preB q88 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q515 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q514 rfl
                          have q517 := fun (q217 : Cash.L.D q218 6) => Cash.L.Product.conflict _ _ _ q515 _ _ _ (Cash.L.refute _ _ q513) (Cash.L.refute _ _ q513) q217 (@Eq.refl Bool true)
                          have q518 := Cash.Proof.preB q88 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q519 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q518 rfl
                          have q521 := fun (q215 : Cash.L.D q216 6) => Cash.L.Product.conflict _ _ _ q519 _ _ _ (Cash.L.refute _ _ q517) (Cash.L.refute _ _ q475) q215 (@Eq.refl Bool true)
                          have q522 := Cash.Proof.preB q88 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q523 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q522 rfl
                          have q525 := fun (q214 : Cash.L.D q89 6) => Cash.L.Product.conflict _ _ _ q523 _ _ _ (Cash.L.refute _ _ q521) (Cash.L.refute _ _ q521) q214 (@Eq.refl Bool true)
                          have q527 := fun (q213 : Cash.L.D q90 6) => Cash.L.Product.conflict _ _ _ q92 _ _ _ (Cash.L.refute _ _ q525) (Cash.L.refute _ _ q525) q213 rfl
                          have q528 := Cash.Proof.preB q88 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q529 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q528 rfl
                          have q531 := fun (q211 : Cash.L.D q212 6) => Cash.L.Product.conflict _ _ _ q529 _ _ _ (Cash.L.refute _ _ q527) (Cash.L.refute _ _ q527) q211 (@Eq.refl Bool true)
                          have q532 := Cash.Proof.preB q88 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q533 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q532 rfl
                          have q535 := fun (q210 : Cash.L.D q207 6) => Cash.L.Product.conflict _ _ _ q533 _ _ _ (Cash.L.refute _ _ q531) (Cash.L.refute _ _ q531) q210 (@Eq.refl Bool true)
                          have q536 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q8 q88)
                          have q537 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q536 q171) q110
                          have q538 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q537 q481) (@Cash.Proof.normAtom ℝ q8 q88) q485
                          have q539 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q538 q186) (@Cash.Proof.normAtom ℝ q8 q88) q491
                          have q540 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q539 q495) (@Cash.Proof.normAtom ℝ q8 q88) q499
                          have q541 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q540 q503) q507
                          have q542 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q541 q511) q515
                          have q543 := Cash.Proof.powSucc _ _ _ _ _ q542 (@Cash.Proof.normAtom ℝ q8 q88) q519
                          have q544 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q543 q523) q92
                          have q545 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q544 q529) q533
                          have q546 := @Cash.Proof.cLeaf ℝ q8 q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q547 := @Cash.Proof.normNeg ℝ _ (q88 ^ 10000 :) q207 (Cash.Proof.leaf ⟨0, 1, 0⟩ q206) q545 q546
                          have q548 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast q3.n)) q547 (@Cash.Proof.ajs ℝ _ q203 _)
                          have q549 := And.right (And.right (And.right (And.right (Dial.pay q3))))
                          have q550 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q548 (And.left q549)
                          have q551 := @Cash.Proof.cLeaf ℝ q8 q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q552 := @Cash.Proof.cLeaf ℝ q8 q202 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q553 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q206) q203 q207 (Cash.Proof.leaf ⟨0, 1, 0⟩ q202) Cash.Proof.z Cash.Proof.z Cash.Proof.z q551 q552 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q554 := @Cash.Proof.cLeaf ℝ q8 q202 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q555 := @Cash.Proof.both ℝ _ q207 (Cash.Proof.leaf ⟨0, 1, 0⟩ q202) (Cash.Proof.leaf ⟨0, 1, 0⟩ q206) q203 Cash.Proof.z Cash.Proof.z Cash.Proof.z q546 q554 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q556 := Cash.L.negD _ _ 6 q555 (Cash.L.negD _ _ 5 q553 (Cash.L.packD _ _ q550))
                          have q557 := Cash.Proof.left0 _ _ _ _ _ q551 (@Cash.Proof.azl ℝ q8 q203)
                          have q558 := @Cash.Proof.cLeaf ℝ q8 q208 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q559 := @Cash.Proof.left1 ℝ _ q205 (Cash.Proof.leaf ⟨0, 1, 0⟩ q208) (Cash.Proof.leaf ⟨1, 0, 0⟩ q208) Cash.Proof.z q205 q558 (@Cash.Proof.azr ℝ q8 q205)
                          have q561 := fun (q201 : Cash.L.D q209 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q203) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q207) q557 q559 _ _ 5 _
                            (@Cash.L.topD ℝ q8 q203) (Cash.L.refute _ _ q535) q556 q201 (@Eq.refl Bool true)
                          have q562 := @Cash.L.unpackD ℝ q8 q209 Cash.Proof.Kind.ge (Cash.L.refute _ _ q561)
                          have q563 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q204) rfl
                          have q564 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q208) (@Eq.refl Bool true)
                          let q565 := Cash.Proof.leaf ⟨4, 0, 0⟩ q204
                          let q566 := Cash.Proof.leaf ⟨0, 4, 0⟩ q208
                          have q567 := Cash.Proof.mulL _ _ _ _ _ _ q563 q564 (@Cash.Proof.aj ℝ q8 q565 q566)
                          have q568 := Cash.Proof.hmul _ _ _ _ _ q562 (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q567
                          let q569 := Cash.Proof.node q179 q196
                          let q570 := Cash.Proof.node q569 q565
                          have q571 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q569 q565) (@Cash.Proof.aj ℝ q8 q570 q180)
                          let q572 := Cash.Proof.node q570 q180
                          have q573 := Cash.Proof.left0 _ _ _ _ _ q571 (@Cash.Proof.aj ℝ q8 q572 q197)
                          have q574 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q572 q197) q566
                          have q575 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q200 q568 (Cash.Proof.right0 _ _ _ _ _ q573 q574)
                          have q576 := @Cash.Proof.aLeaf ℝ q8 q372 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q577 := @Cash.Proof.cLeaf ℝ q8 q372 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q578 := Cash.Proof.pre (Cash.L.Lg q268) 1 Cash.Proof.eps
                          let q579 := Cash.Proof.leaf ⟨1, 0, 0⟩ q578
                          have q580 := Cash.Proof.left1 _ _ _ _ _ q577 (@Cash.Proof.azr ℝ q8 q579)
                          have q581 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q271) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q268) q384 q576 q580
                          have q582 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨163840000, 0, 0⟩) (⟨163840000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q578) (@Eq.refl Bool true)
                          have q583 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨163840000, 0, 0⟩) (⟨0, 327680000, 0⟩) (@Cash.Proof.epsR ℝ q8 q372) rfl
                          let q584 := Cash.Proof.leaf ⟨163840000, 0, 0⟩ q578
                          let q585 := Cash.Proof.leaf ⟨0, 327680000, 0⟩ q372
                          have q586 := Cash.Proof.mulL _ _ _ _ _ _ q582 q583 (@Cash.Proof.aj ℝ q8 q584 q585)
                          have q587 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q581)) q586
                          let q588 := Cash.Proof.node q570 q584
                          have q589 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q570 q584) (@Cash.Proof.aj ℝ q8 q588 q180)
                          let q590 := Cash.Proof.node q588 q180
                          have q591 := Cash.Proof.left0 _ _ _ _ _ q589 (@Cash.Proof.aj ℝ q8 q590 q197)
                          have q592 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q590 q197) (Cash.Proof.node q566 q585)
                          have q593 := Cash.Proof.both _ _ _ _ _ _ _ q591 (@Cash.Proof.aj ℝ q8 q566 q585) q592
                          have q594 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q575 q587 q593
                          have q597 := fun (q595 : Cash.L.D q473 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q169) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q240) q468 q472 _ _ 5 _
                            (@Cash.L.topD ℝ q8 q169) (Cash.L.refute _ _ q446) q467 q595 rfl
                          have q598 := @Cash.L.unpackD ℝ q8 q473 Cash.Proof.Kind.ge (Cash.L.refute _ _ q597)
                          have q599 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000, 0, 0⟩) (⟨40000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q172) rfl
                          have q600 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40000, 0, 0⟩) (⟨0, 40000, 0⟩) (@Cash.Proof.epsR ℝ q8 q469) rfl
                          let q601 := Cash.Proof.leaf ⟨0, 40000, 0⟩ q469
                          have q602 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨40000, 0, 0⟩ q172) q601
                          have q603 := Cash.Proof.hmul _ _ _ _ _ q598 (@Cash.Proof.hpos ℝ q8 (⟨40000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q599 q600 q602)
                          have q604 := @Cash.Proof.aLeaf ℝ q8 q172 (⟨0, 32768, 0⟩) (⟨40000, 0, 0⟩) (⟨7232, 0, 0⟩) rfl
                          let q605 := Cash.Proof.leaf ⟨7232, 0, 0⟩ q172
                          have q606 := Cash.Proof.left1 _ _ _ _ _ q604 (@Cash.Proof.aj ℝ q8 q588 q605)
                          let q607 := Cash.Proof.node q588 q605
                          have q608 := Cash.Proof.left0 _ _ _ _ _ q606 (@Cash.Proof.aj ℝ q8 q607 q197)
                          let q609 := Cash.Proof.node q585 q601
                          have q610 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q585 q601) (@Cash.Proof.aj ℝ q8 q566 q609)
                          have q611 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q607 q197) (Cash.Proof.node q566 q609)
                          have q612 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q594 q603 (Cash.Proof.both _ _ _ _ _ _ _ q608 q610 q611)
                          let q613 := Cash.Proof.node q145 (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          let q614 := Cash.Proof.node q613 q607
                          have q615 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q613 q607) (@Cash.Proof.aj ℝ q8 q614 q197)
                          have q616 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 3184332800000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q601
                          let q617 := Cash.Proof.node q601 (Cash.Proof.leaf ⟨0, 3184332800000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q618 := Cash.Proof.right1 _ _ _ _ _ q616 (@Cash.Proof.aj ℝ q8 q585 q617)
                          let q619 := Cash.Proof.node q585 q617
                          have q620 := Cash.Proof.right1 _ _ _ _ _ q618 (@Cash.Proof.aj ℝ q8 q566 q619)
                          let q621 := Cash.Proof.node q614 q197
                          let q622 := Cash.Proof.node q566 q619
                          have q623 := Cash.Proof.both _ _ _ _ _ _ _ q615 q620 (@Cash.Proof.aj ℝ q8 q621 q622)
                          have q624 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q621 q622) q146
                          have q625 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q167 q612 (Cash.Proof.left0 _ _ _ _ _ q623 q624)
                          let q626 := Cash.Proof.pre (Cash.L.Lg q256) 1 Cash.Proof.eps
                          have q627 := @Cash.Proof.aLeaf ℝ q8 q626 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q628 := @Cash.Proof.cLeaf ℝ q8 q626 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q629 := Cash.Proof.pre (Cash.L.Lg q254) 1 Cash.Proof.eps
                          let q630 := Cash.Proof.leaf ⟨1, 0, 0⟩ q629
                          have q631 := Cash.Proof.left1 _ _ _ _ _ q628 (@Cash.Proof.azr ℝ q8 q630)
                          have q632 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q256) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q254) q414 q627 q631
                          have q633 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5120000, 0, 0⟩) (⟨5120000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q629) (@Eq.refl Bool true)
                          have q634 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨5120000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q8 q626) (@Eq.refl Bool true)
                          let q635 := Cash.Proof.leaf ⟨5120000, 0, 0⟩ q629
                          let q636 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ q626
                          have q637 := Cash.Proof.mulL _ _ _ _ _ _ q633 q634 (@Cash.Proof.aj ℝ q8 q635 q636)
                          have q638 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q632)) q637
                          let q640 := Cash.Proof.pre (Cash.L.Lg q234) 1 Cash.Proof.eps
                          let q641 := Cash.Proof.leaf ⟨1, 0, 0⟩ q640
                          let q642 := Cash.Proof.node (Cash.Proof.node q471 (Cash.Proof.leaf ⟨0, 1, 0⟩ q187)) q641
                          have q643 := @Cash.Proof.cLeaf ℝ q8 q640 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q644 := @Cash.Proof.cLeaf ℝ q8 q172 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q645 := Cash.Proof.leaf ⟨1, 0, 0⟩ q187
                          have q646 := Cash.Proof.left0 _ _ _ _ _ q644 (@Cash.Proof.azl ℝ q8 q645)
                          have q647 := Cash.Proof.both _ _ _ _ _ _ _ q646 q643 (@Cash.Proof.azr ℝ q8 q645)
                          have q648 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q234) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q169) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q183) q485
                            (@Cash.Proof.ajs ℝ q8 q641 q471) q647
                          have q649 := @Cash.L.weaken ℝ _ q183 1 3 rfl (Cash.L.refute _ _ q487)
                          have q650 := @Cash.Proof.cLeaf ℝ q8 q640 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q651 := @Cash.Proof.cLeaf ℝ q8 q172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q652 := @Cash.Proof.cLeaf ℝ q8 q187 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q653 := @Cash.Proof.both ℝ _ q471 (Cash.Proof.leaf ⟨0, 1, 0⟩ q187) (Cash.Proof.leaf ⟨0, 1, 0⟩ q172) q645 Cash.Proof.z Cash.Proof.z Cash.Proof.z q651 q652 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q654 := Cash.Proof.both _ _ _ _ _ _ _ q653 q650 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q656 := fun (q639 : Cash.L.D q642 3) => Cash.L.orClash _ _ _ _ q648 q649 (Cash.L.negD _ _ _ q654 q639)
                          have q657 := @Cash.L.unpackD ℝ q8 q642 Cash.Proof.Kind.eq (Cash.L.refute _ _ q656)
                          have q658 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q8 q640) rfl
                          have q659 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q8 q172) rfl
                          have q660 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q187) rfl
                          let q661 := Cash.Proof.leaf ⟨0, 4096, 0⟩ q172
                          let q662 := Cash.Proof.leaf ⟨4096, 0, 0⟩ q187
                          have q663 := Cash.Proof.mulL _ _ _ _ _ _ q659 q660 (@Cash.Proof.aj ℝ q8 q661 q662)
                          let q664 := Cash.Proof.leaf ⟨0, 4096, 0⟩ q640
                          have q665 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q661 q662) q664
                          have q666 := Cash.Proof.heqMul _ _ _ q657 (Cash.Proof.mulL _ _ _ _ _ _ q663 q658 q665)
                          have q667 := @Cash.Proof.aLeaf ℝ q8 q324 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q668 := @Cash.Proof.cLeaf ℝ q8 q324 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q669 := Cash.Proof.pre (Cash.L.Lg q283) 1 Cash.Proof.eps
                          let q670 := Cash.Proof.leaf ⟨1, 0, 0⟩ q669
                          have q671 := Cash.Proof.left1 _ _ _ _ _ q668 (@Cash.Proof.azr ℝ q8 q670)
                          have q672 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q286) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q283) q337 q667 q671
                          have q673 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6400000000, 0, 0⟩) (⟨6400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q669) (@Eq.refl Bool true)
                          have q674 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨6400000000, 0, 0⟩) (⟨0, 12800000000, 0⟩) (@Cash.Proof.epsR ℝ q8 q324) rfl
                          let q675 := Cash.Proof.leaf ⟨6400000000, 0, 0⟩ q669
                          let q676 := Cash.Proof.leaf ⟨0, 12800000000, 0⟩ q324
                          have q677 := Cash.Proof.mulL _ _ _ _ _ _ q673 q674 (@Cash.Proof.aj ℝ q8 q675 q676)
                          have q678 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q672)) q677
                          let q679 := Cash.Proof.node q662 q675
                          have q680 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q662 q675) (@Cash.Proof.aj ℝ q8 q679 q676)
                          let q681 := Cash.Proof.node q679 q676
                          have q682 := Cash.Proof.left1 _ _ _ _ _ q680 (@Cash.Proof.aj ℝ q8 q661 q681)
                          have q683 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q661 q681) q664
                          have q684 := Cash.Proof.hadd _ _ _ _ _ q666 q678 (Cash.Proof.left0 _ _ _ _ _ q682 q683)
                          have q687 := fun (q685 : Cash.L.D q328 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q286) q297 q299 q333 _ _ _ 2 (@Cash.L.topD ℝ q8 q286) q302 q321
                            (@Cash.L.negD ℝ _ q328 _ 1 q327 q685) rfl
                          have q688 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q331) (Cash.Proof.leaf
                            ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q327 (Cash.L.refute _ _ q687))
                          have q689 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨12800000000, 0, 0⟩) (⟨0, 76800000000, 0⟩) q60 rfl
                          have q690 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12800000000, 0, 0⟩) (⟨12800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q324) rfl
                          have q691 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12800000000, 0, 0⟩) (⟨0, 12800000000, 0⟩) q158 rfl
                          let q692 := Cash.Proof.leaf ⟨12800000000, 0, 0⟩ q324
                          have q693 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q692
                          have q694 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q692) (Cash.Proof.leaf
                            ⟨0, 76800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q695 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q691 q690 q693) q689 q694
                          have q696 := Cash.Proof.hmul _ _ _ _ _ q688 (@Cash.Proof.hpos ℝ q8 (⟨12800000000, 0, 0⟩) rfl) q695
                          have q697 := @Cash.Proof.cLeaf ℝ q8 q324 (⟨0, 12800000000, 0⟩) (⟨12800000000, 0, 0⟩) rfl
                          have q698 := @Cash.Proof.left1 ℝ _ q679 q676 q692 Cash.Proof.z q679 q697 (@Cash.Proof.azr ℝ q8 q679)
                          have q699 := @Cash.Proof.ajs ℝ q8 q661 (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          let q700 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q661
                          have q701 := Cash.Proof.both _ _ _ _ _ _ _ q699 q698 (@Cash.Proof.aj ℝ q8 q700 q679)
                          let q702 := Cash.Proof.node q700 q679
                          have q703 := @Cash.Proof.aj ℝ q8 q702 (Cash.Proof.leaf ⟨0, 76800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q704 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q702 (Cash.Proof.leaf ⟨0, 76800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q664
                          have q705 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q701 q703) q704
                          have q706 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q684 q696 q705
                          let q708 := Cash.Proof.pre (Cash.L.Lg q248) 1 Cash.Proof.eps
                          let q709 := Cash.Proof.leaf ⟨1, 0, 0⟩ q708
                          let q710 := Cash.Proof.pre (Cash.L.Lg q250) 1 Cash.Proof.eps
                          let q711 := Cash.Proof.node (Cash.Proof.node q709 q379) (Cash.Proof.leaf ⟨0, 1, 0⟩ q710)
                          let q712 := Cash.Proof.leaf ⟨1, 0, 0⟩ q710
                          have q713 := Cash.Proof.left1 _ _ _ _ _ q376 (@Cash.Proof.azr ℝ q8 q709)
                          have q714 := @Cash.Proof.cLeaf ℝ q8 q710 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q715 := Cash.Proof.both _ _ _ _ _ _ _ q713 q714 (@Cash.Proof.azr ℝ q8 q709)
                          have q716 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q250) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q271) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q248) q428
                            (@Cash.Proof.ajs ℝ q8 q712 q373) q715
                          have q717 := @Cash.L.weaken ℝ _ q248 1 3 rfl (Cash.L.refute _ _ q430)
                          have q718 := fun (q707 : Cash.L.D q711 3) => Cash.L.orClash _ _ _ _ q716 q717 q707
                          have q719 := @Cash.L.unpackD ℝ q8 q711 Cash.Proof.Kind.eq (Cash.L.refute _ _ q718)
                          have q720 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨640000, 0, 0⟩) (⟨0, 640000, 0⟩) (@Cash.Proof.epsR ℝ q8 q710) rfl
                          have q721 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640000, 0, 0⟩) (⟨640000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q708) (@Eq.refl Bool true)
                          have q722 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨640000, 0, 0⟩) (⟨0, 640000, 0⟩) (@Cash.Proof.epsR ℝ q8 q372) rfl
                          let q723 := Cash.Proof.leaf ⟨640000, 0, 0⟩ q708
                          let q724 := Cash.Proof.leaf ⟨0, 640000, 0⟩ q372
                          have q725 := Cash.Proof.mulL _ _ _ _ _ _ q721 q722 (@Cash.Proof.aj ℝ q8 q723 q724)
                          let q726 := Cash.Proof.leaf ⟨0, 640000, 0⟩ q710
                          have q727 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q723 q724) q726
                          have q728 := Cash.Proof.heqMul _ _ _ q719 (Cash.Proof.mulL _ _ _ _ _ _ q725 q720 q727)
                          let q729 := Cash.Proof.node q679 q723
                          have q730 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q679 q723) (@Cash.Proof.aj ℝ q8 q700 q729)
                          have q731 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 76800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q724
                          let q732 := Cash.Proof.node q700 q729
                          let q733 := Cash.Proof.node q724 (Cash.Proof.leaf ⟨0, 76800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q734 := Cash.Proof.both _ _ _ _ _ _ _ q730 q731 (@Cash.Proof.aj ℝ q8 q732 q733)
                          have q735 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q732 q733) (Cash.Proof.node q664 q726)
                          have q736 := Cash.Proof.both _ _ _ _ _ _ _ q734 (@Cash.Proof.aj ℝ q8 q664 q726) q735
                          have q737 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q706 q728 q736
                          let q738 := Cash.Proof.node q635 q729
                          have q739 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q635 q729) (@Cash.Proof.aj ℝ q8 q700 q738)
                          let q740 := Cash.Proof.node q700 q738
                          have q741 := Cash.Proof.right0 _ _ _ _ _ q739 (@Cash.Proof.aj ℝ q8 q740 q733)
                          let q742 := Cash.Proof.node q726 q636
                          have q743 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q636 q726) (@Cash.Proof.aj ℝ q8 q664 q742)
                          have q744 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q740 q733) (Cash.Proof.node q664 q742)
                          have q745 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q638 q737 (Cash.Proof.both _ _ _ _ _ _ _ q741 q743 q744)
                          have q746 := @Cash.Proof.cLeaf ℝ q8 q187 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
                          have q747 := @Cash.Proof.right0 ℝ _ q662 q675 q197 Cash.Proof.z q675 q746 (@Cash.Proof.azl ℝ q8 q675)
                          let q748 := Cash.Proof.node q675 q723
                          have q749 := @Cash.Proof.right0 ℝ _ q679 q723 q197 q675 q748 q747 (@Cash.Proof.aj ℝ q8 q675 q723)
                          have q750 := Cash.Proof.right1 _ _ _ _ _ q749 (@Cash.Proof.aj ℝ q8 q635 q748)
                          have q751 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨12800000000, 0, 0⟩) (⟨0, 12800000000, 0⟩) rfl
                          have q752 := Cash.Proof.left1 _ _ _ _ _ q751 (@Cash.Proof.azr ℝ q8 q145)
                          have q753 := @Cash.Proof.aLeaf ℝ q8 q172 (⟨7232, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨3136, 0, 0⟩) rfl
                          let q754 := Cash.Proof.leaf ⟨3136, 0, 0⟩ q172
                          have q755 := Cash.Proof.left1 _ _ _ _ _ q753 (@Cash.Proof.aj ℝ q8 q588 q754)
                          let q756 := Cash.Proof.node q588 q754
                          have q757 := Cash.Proof.both _ _ _ _ _ _ _ q752 q755 (@Cash.Proof.aj ℝ q8 q145 q756)
                          let q758 := Cash.Proof.node q145 q756
                          let q759 := Cash.Proof.node q635 q748
                          have q760 := Cash.Proof.both _ _ _ _ _ _ _ q757 q750 (@Cash.Proof.aj ℝ q8 q758 q759)
                          have q761 := @Cash.Proof.aLeaf ℝ q8 q372 (⟨0, 327680000, 0⟩) (⟨0, 640000, 0⟩) (⟨0, 328320000, 0⟩) rfl
                          have q762 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3184332800000000, 17856⟩) (⟨0, 76800000000, 0⟩) (⟨0, 4555750400000000, 17856⟩) rfl
                          have q763 := @Cash.Proof.aj ℝ q8 q601 (Cash.Proof.leaf ⟨0, 4555750400000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          let q764 := Cash.Proof.leaf ⟨0, 328320000, 0⟩ q372
                          let q765 := Cash.Proof.node q601 (Cash.Proof.leaf ⟨0, 4555750400000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q766 := Cash.Proof.both _ _ _ _ _ _ _ q761 (Cash.Proof.left1 _ _ _ _ _ q762 q763) (@Cash.Proof.aj ℝ q8 q764 q765)
                          let q767 := Cash.Proof.node q764 q765
                          have q768 := Cash.Proof.left1 _ _ _ _ _ q766 (@Cash.Proof.aj ℝ q8 q566 q767)
                          have q769 := Cash.Proof.both _ _ _ _ _ _ _ q760 q768 (@Cash.Proof.aj ℝ _ _ _)
                          let q770 := Cash.Proof.node q664 q146
                          have q771 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q146 q664) (@Cash.Proof.aj ℝ q8 q770 q742)
                          have q772 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.node q758 q759) (Cash.Proof.node q566 q767)) (Cash.Proof.node q770 q742)
                          have q773 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q625 q745 (Cash.Proof.both _ _ _ _ _ _ _ q769 q771 q772)
                          have q774 := @Cash.Proof.cLeaf ℝ q8 q111 (⟨0, 16384, 0⟩) (⟨16384, 0, 0⟩) rfl
                          have q775 := @Cash.Proof.right0 ℝ _ q179 q196 q121 Cash.Proof.z q196 q774 (@Cash.Proof.azl ℝ q8 q196)
                          let q776 := Cash.Proof.node q196 q565
                          have q777 := @Cash.Proof.right0 ℝ _ q569 q565 q121 q196 q776 q775 (@Cash.Proof.aj ℝ q8 q196 q565)
                          have q778 := Cash.Proof.right0 _ _ _ _ _ q777 (@Cash.Proof.aj ℝ q8 q776 q584)
                          let q779 := Cash.Proof.node q776 q584
                          have q780 := Cash.Proof.right0 _ _ _ _ _ q778 (@Cash.Proof.aj ℝ q8 q779 q754)
                          let q781 := Cash.Proof.node q779 q754
                          have q782 := Cash.Proof.right1 _ _ _ _ _ q780 (@Cash.Proof.aj ℝ q8 q145 q781)
                          let q783 := Cash.Proof.node q145 q781
                          have q784 := Cash.Proof.right0 _ _ _ _ _ q782 (@Cash.Proof.aj ℝ q8 q783 q759)
                          let q785 := Cash.Proof.node q783 q759
                          have q786 := Cash.Proof.left1 _ _ _ _ _ q784 (@Cash.Proof.aj ℝ q8 q125 q785)
                          have q787 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 315780554253149447080674, 17856⟩) (⟨0, 4555750400000000, 17856⟩)
                            (⟨0, 315780558808899847080674, 17856⟩) rfl
                          have q788 := @Cash.Proof.aj ℝ q8 q601 (Cash.Proof.leaf ⟨0, 315780558808899847080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          let q789 := Cash.Proof.node q601 (Cash.Proof.leaf ⟨0, 315780558808899847080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q790 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q787 q788) (@Cash.Proof.aj ℝ q8 q764 q789)
                          let q791 := Cash.Proof.node q84 q566
                          let q792 := Cash.Proof.node q764 q789
                          have q793 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q84 q566) q790 (@Cash.Proof.aj ℝ q8 q791 q792)
                          have q794 := Cash.Proof.both _ _ _ _ _ _ _ q786 q793 (@Cash.Proof.aj ℝ _ _ _)
                          let q795 := Cash.Proof.node q103 q770
                          have q796 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q103 q770) (@Cash.Proof.aj ℝ q8 q795 q742)
                          have q797 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.node q125 q785) (Cash.Proof.node q791 q792)) (Cash.Proof.node q795 q742)
                          have q798 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q131 q773 (Cash.Proof.both _ _ _ _ _ _ _ q794 q796 q797)
                          let q799 := Cash.Proof.pre (Real.log q9) 1 Cash.Proof.eps
                          have q800 := @Cash.Proof.cLeaf ℝ q8 q799 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q801 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (Real.log q9)) q800
                          let q802 := Cash.Proof.pre (Real.log q10) 1 Cash.Proof.eps
                          have q803 := @Cash.Proof.cLeaf ℝ q8 q802 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q804 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (Real.log q10)) q803
                          let q805 := Cash.Proof.leaf ⟨0, 1, 0⟩ q799
                          have q806 := @Cash.Proof.ajs ℝ q8 q805 (Cash.Proof.leaf ⟨0, 1, 0⟩ q802)
                          have q807 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q801 q804 q806) (And.right (And.right (Cash.L.Rules.inv q9)))
                          have q808 := @Cash.Proof.cLeaf ℝ q8 q802 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q809 := @Cash.Proof.cLeaf ℝ q8 q799 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q810 := Cash.Proof.leaf ⟨1, 0, 0⟩ q802
                          let q811 := Cash.Proof.leaf ⟨1, 0, 0⟩ q799
                          have q812 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q802) q805 q810 q811 Cash.Proof.z Cash.Proof.z Cash.Proof.z q808 q809 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q813 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q810 q811) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q812 (Cash.L.packD _ _ q807))
                          have q814 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q802) (@Eq.refl Bool true)
                          have q815 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q799) rfl
                          let q816 := Cash.Proof.leaf ⟨0, 4, 0⟩ q802
                          let q817 := Cash.Proof.leaf ⟨0, 4, 0⟩ q799
                          have q818 := Cash.Proof.mulL _ _ _ _ _ _ q814 q815 (@Cash.Proof.aj ℝ q8 q816 q817)
                          have q819 := @Cash.Proof.aLeaf ℝ q8 q578 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q820 := @Cash.Proof.cLeaf ℝ q8 q578 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q821 := Cash.Proof.pre (Cash.L.Lg q266) 1 Cash.Proof.eps
                          let q822 := Cash.Proof.leaf ⟨1, 0, 0⟩ q821
                          have q823 := Cash.Proof.left0 _ _ _ _ _ q820 (@Cash.Proof.azl ℝ q8 q822)
                          have q824 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q268) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q266) q388 q819 q823
                          have q825 := @Cash.Proof.cLeaf ℝ q8 q821 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q826 := Cash.Proof.both _ _ _ _ _ _ _ q820 q825 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q827 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q578) rfl
                          have q828 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q821) rfl
                          let q829 := Cash.Proof.leaf ⟨0, 1, 1⟩ q821
                          have q830 := Cash.Proof.mulL _ _ _ _ _ _ q827 q828 (@Cash.Proof.aj ℝ q8 q579 q829)
                          have q831 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q830 (Cash.L.negD _ _ 4 q826 (Cash.L.packD _ _ q824))
                          have q832 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q579 q829) Cash.Proof.Kind.eq q831
                          have q833 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 163840000, 0⟩) (⟨0, 163840000, 0⟩) (@Cash.Proof.epsR ℝ q8 q578) rfl
                          have q834 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 163840000, 0⟩) (⟨81920000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q821) rfl
                          let q835 := Cash.Proof.leaf ⟨0, 163840000, 0⟩ q578
                          let q836 := Cash.Proof.leaf ⟨81920000, 0, 0⟩ q821
                          have q837 := Cash.Proof.mulL _ _ _ _ _ _ q833 q834 (@Cash.Proof.aj ℝ q8 q835 q836)
                          let q838 := Cash.Proof.pre (Cash.L.Lg q244) 1 Cash.Proof.eps
                          have q839 := @Cash.Proof.aLeaf ℝ q8 q838 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q840 := @Cash.Proof.cLeaf ℝ q8 q838 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q841 := Cash.Proof.pre (Cash.L.Lg q242) 1 Cash.Proof.eps
                          let q842 := Cash.Proof.leaf ⟨1, 0, 0⟩ q841
                          have q843 := Cash.Proof.left1 _ _ _ _ _ q840 (@Cash.Proof.azr ℝ q8 q842)
                          have q844 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q244) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q242) q440 q839 q843
                          have q845 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80000, 0, 0⟩) (⟨80000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q841) (@Eq.refl Bool true)
                          have q846 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨80000, 0, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ q8 q838) (@Eq.refl Bool true)
                          let q847 := Cash.Proof.leaf ⟨80000, 0, 0⟩ q841
                          let q848 := Cash.Proof.leaf ⟨0, 160000, 0⟩ q838
                          have q849 := Cash.Proof.mulL _ _ _ _ _ _ q845 q846 (@Cash.Proof.aj ℝ q8 q847 q848)
                          have q850 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q844)) q849
                          let q851 := Cash.Proof.pre (Cash.L.Lg q277) 1 Cash.Proof.eps
                          have q852 := @Cash.Proof.aLeaf ℝ q8 q851 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q853 := @Cash.Proof.cLeaf ℝ q8 q851 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q854 := @Cash.Proof.left1 ℝ _ q378 (Cash.Proof.leaf ⟨0, 2, 0⟩ q851) (Cash.Proof.leaf ⟨2, 0, 0⟩ q851) Cash.Proof.z q378 q853 (@Cash.Proof.azr ℝ q8 q378)
                          have q855 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q277) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q275) q353 q852 q854
                          have q856 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨400000000, 0, 0⟩) (⟨400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q370) rfl
                          have q857 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨400000000, 0, 0⟩) (⟨0, 800000000, 0⟩) (@Cash.Proof.epsR ℝ q8 q851) (@Eq.refl Bool true)
                          let q858 := Cash.Proof.leaf ⟨400000000, 0, 0⟩ q370
                          let q859 := Cash.Proof.leaf ⟨0, 800000000, 0⟩ q851
                          have q860 := Cash.Proof.mulL _ _ _ _ _ _ q856 q857 (@Cash.Proof.aj ℝ q8 q858 q859)
                          have q861 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q855)) q860
                          have q862 := Cash.Proof.hadd _ _ _ _ _ q850 q861 (@Cash.Proof.right0 ℝ _ q858 q859 _ _ _ (@Cash.Proof.left0 ℝ _ q847 q848 q858 _ _ (@Cash.Proof.aj ℝ _ q847 q858) (@Cash.Proof.aj ℝ _ _ q848))
                            (@Cash.Proof.aj ℝ _ _ q859))
                          let q863 := Cash.Proof.node q847 q858
                          let q864 := Cash.Proof.node q836 q863
                          have q865 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q836 q863) (@Cash.Proof.aj ℝ q8 q864 q848)
                          let q866 := Cash.Proof.node q864 q848
                          have q867 := Cash.Proof.left1 _ _ _ _ _ q865 (@Cash.Proof.aj ℝ q8 q835 q866)
                          have q868 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q835 q866) q859
                          have q869 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q832 q837) q862 (Cash.Proof.right0 _ _ _ _ _ q867 q868)
                          have q870 := @Cash.Proof.aLeaf ℝ q8 q669 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q871 := @Cash.Proof.cLeaf ℝ q8 q669 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q872 := Cash.Proof.pre (Cash.L.Lg q281) 1 Cash.Proof.eps
                          let q873 := Cash.Proof.leaf ⟨1, 0, 0⟩ q872
                          have q874 := Cash.Proof.left0 _ _ _ _ _ q871 (@Cash.Proof.azl ℝ q8 q873)
                          have q875 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q283) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q281) q341 q870 q874
                          have q876 := @Cash.Proof.cLeaf ℝ q8 q872 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q877 := Cash.Proof.both _ _ _ _ _ _ _ q871 q876 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q878 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q669) rfl
                          have q879 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q872) rfl
                          let q880 := Cash.Proof.leaf ⟨0, 1, 1⟩ q872
                          have q881 := Cash.Proof.mulL _ _ _ _ _ _ q878 q879 (@Cash.Proof.aj ℝ q8 q670 q880)
                          have q882 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q881 (Cash.L.negD _ _ 4 q877 (Cash.L.packD _ _ q875))
                          have q883 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q670 q880) Cash.Proof.Kind.eq q882
                          have q884 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6400000000, 0⟩) (⟨0, 6400000000, 0⟩) (@Cash.Proof.epsR ℝ q8 q669) rfl
                          have q885 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 6400000000, 0⟩) (⟨3200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q872) rfl
                          let q886 := Cash.Proof.leaf ⟨0, 6400000000, 0⟩ q669
                          let q887 := Cash.Proof.leaf ⟨3200000000, 0, 0⟩ q872
                          have q888 := Cash.Proof.mulL _ _ _ _ _ _ q884 q885 (@Cash.Proof.aj ℝ q8 q886 q887)
                          have q889 := @Cash.Proof.aLeaf ℝ q8 q629 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q890 := @Cash.Proof.cLeaf ℝ q8 q629 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q891 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q74)
                          have q892 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q254) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q70) q418 q889 (Cash.Proof.left0 _ _ _ _ _ q890 q891)
                          have q893 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q894 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q629) (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) (Cash.Proof.leaf ⟨2, 0, 0⟩ q629) (Cash.Proof.leaf ⟨0, 1, 0⟩ q74) Cash.Proof.z Cash.Proof.z Cash.Proof.z q890 q893
                            (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q895 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q629) rfl
                          have q896 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
                          let q897 := Cash.Proof.leaf ⟨0, 1, 1⟩ q74
                          have q898 := Cash.Proof.mulL _ _ _ _ _ _ q895 q896 (@Cash.Proof.aj ℝ q8 q630 q897)
                          have q899 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q898 (Cash.L.negD _ _ 4 q894 (Cash.L.packD _ _ q892))
                          have q900 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q630 q897) Cash.Proof.Kind.eq q899
                          have q901 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ q8 q629) rfl
                          have q902 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5120000, 0⟩) (⟨2560000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q74) rfl
                          let q903 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ q629
                          let q904 := Cash.Proof.leaf ⟨2560000, 0, 0⟩ q74
                          have q905 := Cash.Proof.mulL _ _ _ _ _ _ q901 q902 (@Cash.Proof.aj ℝ q8 q903 q904)
                          have q906 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q883 q888) (Cash.Proof.heqMul _ _ _ q900 q905) (@Cash.Proof.both ℝ _ q886 q887 q903 q904 _ _ _ (@Cash.Proof.ajs ℝ _ q886 q903)
                            (@Cash.Proof.aj ℝ _ q887 q904) (@Cash.Proof.aj ℝ _ _ _))
                          let q907 := Cash.Proof.node q903 q886
                          let q908 := Cash.Proof.node q887 q904
                          let q909 := Cash.Proof.node q864 q908
                          have q910 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q864 q908) (@Cash.Proof.aj ℝ q8 q909 q848)
                          let q911 := Cash.Proof.node q835 q907
                          let q912 := Cash.Proof.node q909 q848
                          have q913 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q835 q907) q910 (@Cash.Proof.aj ℝ q8 q911 q912)
                          have q914 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q911 q912) q859
                          have q915 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q869 q906 (Cash.Proof.left0 _ _ _ _ _ q913 q914)
                          let q916 := Cash.Proof.node q816 q909
                          have q917 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q816 q909) (@Cash.Proof.aj ℝ q8 q916 q848)
                          let q918 := Cash.Proof.node q916 q848
                          have q919 := Cash.Proof.right1 _ _ _ _ _ q917 (@Cash.Proof.aj ℝ q8 q911 q918)
                          have q920 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q911 q918) (Cash.Proof.node q817 q859)
                          have q921 := Cash.Proof.both _ _ _ _ _ _ _ q919 (@Cash.Proof.aj ℝ q8 q817 q859) q920
                          have q922 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q813 q818) q915 q921
                          have q923 := @Cash.Proof.aLeaf ℝ q8 q708 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q924 := @Cash.Proof.cLeaf ℝ q8 q708 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q925 := Cash.Proof.pre (Cash.L.Lg q246) 1 Cash.Proof.eps
                          let q926 := Cash.Proof.leaf ⟨1, 0, 0⟩ q925
                          have q927 := Cash.Proof.left0 _ _ _ _ _ q924 (@Cash.Proof.azl ℝ q8 q926)
                          have q928 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q248) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q246) q432 q923 q927
                          have q929 := @Cash.Proof.cLeaf ℝ q8 q925 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q930 := Cash.Proof.both _ _ _ _ _ _ _ q924 q929 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q931 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q708) rfl
                          have q932 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q925) rfl
                          let q933 := Cash.Proof.leaf ⟨0, 1, 1⟩ q925
                          have q934 := Cash.Proof.mulL _ _ _ _ _ _ q931 q932 (@Cash.Proof.aj ℝ q8 q709 q933)
                          have q935 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q934 (Cash.L.negD _ _ 4 q930 (Cash.L.packD _ _ q928))
                          have q936 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q709 q933) Cash.Proof.Kind.eq q935
                          have q937 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨0, 640000, 0⟩) (@Cash.Proof.epsR ℝ q8 q708) rfl
                          have q938 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 640000, 0⟩) (⟨320000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q925) rfl
                          let q939 := Cash.Proof.leaf ⟨0, 640000, 0⟩ q708
                          let q940 := Cash.Proof.leaf ⟨320000, 0, 0⟩ q925
                          have q941 := Cash.Proof.mulL _ _ _ _ _ _ q937 q938 (@Cash.Proof.aj ℝ q8 q939 q940)
                          let q942 := Cash.Proof.pre (Cash.L.Lg q212) 1 Cash.Proof.eps
                          have q943 := @Cash.Proof.aLeaf ℝ q8 q942 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q944 := @Cash.Proof.cLeaf ℝ q8 q942 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q945 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q208)
                          have q946 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q212) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q207) q533 q943 (Cash.Proof.left1 _ _ _ _ _ q944 q945)
                          have q947 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q208) rfl
                          have q948 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q8 q942) (@Eq.refl Bool true)
                          let q949 := Cash.Proof.leaf ⟨4, 0, 0⟩ q208
                          let q950 := Cash.Proof.leaf ⟨0, 8, 0⟩ q942
                          have q951 := Cash.Proof.mulL _ _ _ _ _ _ q947 q948 (@Cash.Proof.aj ℝ q8 q949 q950)
                          have q952 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q946)) q951
                          have q953 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q936 q941) q952 (@Cash.Proof.right0 ℝ _ q949 q950 _ _ _ (@Cash.Proof.left1 ℝ _ q939 q940 q949 _ _ (@Cash.Proof.aj ℝ _ q940 q949)
                            (@Cash.Proof.aj ℝ _ q939 _)) (@Cash.Proof.aj ℝ _ _ q950))
                          let q954 := Cash.Proof.node q886 q939
                          have q955 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q886 q939) (@Cash.Proof.aj ℝ q8 q903 q954)
                          let q956 := Cash.Proof.node q903 q954
                          have q957 := Cash.Proof.left1 _ _ _ _ _ q955 (@Cash.Proof.aj ℝ q8 q835 q956)
                          let q958 := Cash.Proof.node q940 q949
                          let q959 := Cash.Proof.node q916 q958
                          have q960 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q916 q958) (@Cash.Proof.aj ℝ q8 q959 q848)
                          let q961 := Cash.Proof.node q835 q956
                          let q962 := Cash.Proof.node q959 q848
                          have q963 := Cash.Proof.both _ _ _ _ _ _ _ q957 q960 (@Cash.Proof.aj ℝ q8 q961 q962)
                          let q964 := Cash.Proof.node q859 q950
                          have q965 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q859 q950) (@Cash.Proof.aj ℝ q8 q817 q964)
                          have q966 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q961 q962) (Cash.Proof.node q817 q964)
                          have q967 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q922 q953 (Cash.Proof.both _ _ _ _ _ _ _ q963 q965 q966)
                          have q970 := fun (q968 : Cash.L.D q380 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q271) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q275) q369 q374 _ _ 5 2
                            (@Cash.L.topD ℝ q8 q271) (Cash.L.refute _ _ q355) q368 (@Cash.L.negD ℝ _ q380 _ 1 q377 q968) rfl
                          have q971 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q370) q373) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q377 (Cash.L.refute _ _ q970))
                          have q972 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨400000000, 0, 0⟩) (⟨0, 400000000, 0⟩) (@Cash.Proof.epsR ℝ q8 q370) rfl
                          have q973 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨400000000, 0, 0⟩) (⟨400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q372) rfl
                          have q974 := Cash.Proof.mulL _ _ _ _ _ _ q972 q973 (@Cash.Proof.aj ℝ _ _ _)
                          have q975 := Cash.Proof.hmul _ _ _ _ _ q971 (@Cash.Proof.hpos ℝ q8 (⟨400000000, 0, 0⟩) rfl) q974
                          have q976 := @Cash.Proof.aLeaf ℝ q8 q802 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q977 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q10) (@Cash.Proof.normAtom ℝ q8 (Real.log q10))
                          let q978 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q10 2 Cash.Proof.eps)
                          have q979 := Cash.Proof.preB q10 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                          have q980 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q979 rfl
                          have q981 := @Cash.Proof.cLeaf ℝ q8 q802 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q982 := Cash.Proof.pre (Cash.L.Lg q978) 1 Cash.Proof.eps
                          let q983 := Cash.Proof.leaf ⟨1, 0, 0⟩ q982
                          have q984 := Cash.Proof.left0 _ _ _ _ _ q981 (@Cash.Proof.azl ℝ q8 q983)
                          have q985 := Cash.L.sqLinked _ _ _ _ _ _ q977 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q978) q980 q976 q984
                          have q986 := @Cash.Proof.cLeaf ℝ q8 q982 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q987 := Cash.Proof.both _ _ _ _ _ _ _ q981 q986 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q988 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q802) rfl
                          have q989 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q982) rfl
                          let q990 := Cash.Proof.leaf ⟨0, 1, 1⟩ q982
                          have q991 := Cash.Proof.mulL _ _ _ _ _ _ q988 q989 (@Cash.Proof.aj ℝ q8 q810 q990)
                          have q992 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q991 (Cash.L.negD _ _ 4 q987 (Cash.L.packD _ _ q985))
                          have q993 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q810 q990) Cash.Proof.Kind.eq q992
                          have q994 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q802) rfl
                          have q995 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q982) rfl
                          let q996 := Cash.Proof.leaf ⟨4, 0, 0⟩ q802
                          let q997 := Cash.Proof.leaf ⟨0, 2, 0⟩ q982
                          have q998 := Cash.Proof.mulL _ _ _ _ _ _ q994 q995 (@Cash.Proof.aj ℝ q8 q996 q997)
                          have q999 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q975 (Cash.Proof.heqMul _ _ _ q993 q998) (@Cash.Proof.both ℝ _ _ _ q996 q997 _ _ _ (@Cash.Proof.ajs ℝ _ _ q996) (@Cash.Proof.aj ℝ _ _ q997)
                            (@Cash.Proof.aj ℝ _ _ _))
                          have q1000 := @Cash.Proof.aLeaf ℝ q8 q925 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1001 := @Cash.Proof.cLeaf ℝ q8 q925 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1002 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q838)
                          have q1003 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q246) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q244) q436 q1000 (Cash.Proof.left0 _ _ _ _ _ q1001 q1002)
                          have q1004 := @Cash.Proof.cLeaf ℝ q8 q838 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1005 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q925) (Cash.Proof.leaf ⟨1, 0, 0⟩ q838) (Cash.Proof.leaf ⟨2, 0, 0⟩ q925) (Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q838) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1001 q1004 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1006 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q925) rfl
                          have q1007 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q838) rfl
                          let q1008 := Cash.Proof.leaf ⟨0, 1, 1⟩ q838
                          have q1009 := Cash.Proof.mulL _ _ _ _ _ _ q1006 q1007 (@Cash.Proof.aj ℝ q8 q926 q1008)
                          have q1010 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1009 (Cash.L.negD _ _ 4 q1005 (Cash.L.packD _ _ q1003))
                          have q1011 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q926 q1008) Cash.Proof.Kind.eq q1010
                          have q1012 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 320000, 0⟩) (@Cash.Proof.epsR ℝ q8 q925) rfl
                          have q1013 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320000, 0⟩) (⟨160000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q838) rfl
                          let q1014 := Cash.Proof.leaf ⟨0, 320000, 0⟩ q925
                          let q1015 := Cash.Proof.leaf ⟨160000, 0, 0⟩ q838
                          have q1016 := Cash.Proof.mulL _ _ _ _ _ _ q1012 q1013 (@Cash.Proof.aj ℝ q8 q1014 q1015)
                          have q1017 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q999 (Cash.Proof.heqMul _ _ _ q1011 q1016) (@Cash.Proof.both ℝ _ _ _ q1014 q1015 _ _ _ (@Cash.Proof.aj ℝ _ _ q1014) (@Cash.Proof.aj ℝ _ _ q1015)
                            (@Cash.Proof.aj ℝ _ _ _))
                          have q1018 := @Cash.Proof.aLeaf ℝ q8 q841 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1019 := @Cash.Proof.cLeaf ℝ q8 q841 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1020 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q469)
                          have q1021 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q242) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q240) q444 q1018 (Cash.Proof.left0 _ _ _ _ _ q1019 q1020)
                          have q1022 := @Cash.Proof.cLeaf ℝ q8 q469 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1023 := Cash.Proof.both _ _ _ _ _ _ _ q1019 q1022 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1024 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q841) rfl
                          have q1025 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q469) rfl
                          let q1026 := Cash.Proof.leaf ⟨0, 1, 1⟩ q469
                          have q1027 := Cash.Proof.mulL _ _ _ _ _ _ q1024 q1025 (@Cash.Proof.aj ℝ q8 q842 q1026)
                          have q1028 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1027 (Cash.L.negD _ _ 4 q1023 (Cash.L.packD _ _ q1021))
                          have q1029 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q842 q1026) Cash.Proof.Kind.eq q1028
                          have q1030 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80000, 0⟩) (⟨0, 80000, 0⟩) (@Cash.Proof.epsR ℝ q8 q841) rfl
                          have q1031 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 80000, 0⟩) (⟨40000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q469) rfl
                          let q1032 := Cash.Proof.leaf ⟨0, 80000, 0⟩ q841
                          let q1033 := Cash.Proof.leaf ⟨40000, 0, 0⟩ q469
                          have q1034 := Cash.Proof.mulL _ _ _ _ _ _ q1030 q1031 (@Cash.Proof.aj ℝ q8 q1032 q1033)
                          let q1036 := Cash.Proof.pre (Cash.L.Lg q25) 1 Cash.Proof.eps
                          let q1037 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1036
                          let q1038 := Cash.Proof.node (Cash.Proof.node q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q1037
                          have q1044 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1036) rfl
                          have q1045 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q13) (@Eq.refl Bool true)
                          have q1046 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                          let q1047 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                          have q1048 := @Cash.Proof.aj ℝ q8 q1047 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          let q1049 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1036
                          have q1050 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1047 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q1049
                          have q1051 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q1045 q1046 q1048) q1044 q1050
                          let q1052 := Cash.Proof.node q1033 q1047
                          have q1053 := @Cash.Proof.aj ℝ q8 q1052 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q1054 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1033 q1047) q1053
                          let q1055 := Cash.Proof.node q1052 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q1056 := Cash.Proof.left1 _ _ _ _ _ q1054 (@Cash.Proof.aj ℝ q8 q1032 q1055)
                          have q1057 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1032 q1055) q1049
                          have q1059 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
                          have q1060 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                          have q1061 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q1062 := Cash.L.log2Lower _ _ q55 (Cash.Proof.left0 _ _ _ _ _ q1060 q1061)
                          have q1063 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1064 := Cash.Proof.both _ _ _ _ _ _ _ q1060 q1063 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1065 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                          have q1066 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q60 rfl
                          have q1067 := Cash.Proof.mulL _ _ _ _ _ _ q1065 q1066 (@Cash.Proof.aj ℝ _ _ _)
                          have q1068 := Cash.L.posScaleD _ _ _ 2 q1059 q1067 (Cash.L.negD _ _ 1 q1064 (Cash.L.packD _ _ q1062))
                          have q1069 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                          have q1070 := Cash.Proof.both _ _ _ _ _ _ _ q314 q1069 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1071 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                            ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q1070 q1068)
                          have q1072 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10944120191860654394701144320303, 0, 892849999999⟩) (⟨0, 10944120191860654394701144320303, 892849999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                          have q1073 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨10944120191860654394701144320303, 0, 892849999999⟩) (⟨315780558808899847062817, 0, 17856⟩) q60 rfl
                          have q1074 := Cash.Proof.mulL _ _ _ _ _ _ q1072 q1073 (@Cash.Proof.aj ℝ _ _ _)
                          have q1075 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨315780558808899847062817, 0, 17856⟩)
                            (⟨315780558808899847080674, 0, 17856⟩) rfl
                          have q1076 := @Cash.Proof.aj ℝ q8 q1052 (Cash.Proof.leaf ⟨315780558808899847080674, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          let q1077 := Cash.Proof.node q1052 (Cash.Proof.leaf ⟨315780558808899847080674, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                          have q1078 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1075 q1076) (@Cash.Proof.aj ℝ q8 q1032 q1077)
                          let q1079 := Cash.Proof.node q1032 q1077
                          have q1080 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 10944120191860654394701144320303, 892849999999⟩ Cash.Proof.eps) q1079
                          have q1081 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10944120191860654394701144320303, 892849999999⟩ Cash.Proof.eps) q1079) q1049
                          have q1082 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1078 q1080) q1081
                          let q1084 := Cash.Proof.pre (Cash.L.Lg q230) 1 Cash.Proof.eps
                          have q1085 := @Cash.Proof.aLeaf ℝ q8 q1084 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1086 := @Cash.Proof.cLeaf ℝ q8 q1084 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q1087 := Cash.Proof.pre (Cash.L.Lg q228) 1 Cash.Proof.eps
                          let q1088 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1087
                          have q1089 := Cash.Proof.left1 _ _ _ _ _ q1086 (@Cash.Proof.azr ℝ q8 q1088)
                          have q1090 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q230) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q228) q495 q1085 q1089
                          have q1091 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1087) (@Eq.refl Bool true)
                          have q1092 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q8 q1084) (@Eq.refl Bool true)
                          let q1093 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1087
                          let q1094 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q1084
                          have q1095 := Cash.Proof.mulL _ _ _ _ _ _ q1091 q1092 (@Cash.Proof.aj ℝ q8 q1093 q1094)
                          have q1096 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1090)) q1095
                          let q1097 := Cash.Proof.node q1077 q1093
                          have q1098 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1077 q1093) (@Cash.Proof.aj ℝ q8 q1032 q1097)
                          let q1099 := Cash.Proof.node q1032 q1097
                          have q1100 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 10944120191860654394701144320303, 892849999999⟩ Cash.Proof.eps) q1099
                          let q1101 := Cash.Proof.node q1094 q1049
                          have q1102 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10944120191860654394701144320303, 892849999999⟩ Cash.Proof.eps) q1099) q1101
                          have q1103 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1098 q1100) (@Cash.Proof.ajs ℝ q8 q1049 q1094) q1102
                          let q1105 := Cash.Proof.leaf ⟨0, 400000000, 0⟩ q370
                          let q1106 := Cash.Proof.node q1032 q1105
                          have q1107 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1105 q1032) (@Cash.Proof.aj ℝ q8 q996 q1106)
                          let q1108 := Cash.Proof.node q996 q1106
                          have q1109 := Cash.Proof.left0 _ _ _ _ _ q1107 (@Cash.Proof.aj ℝ q8 q1108 q1014)
                          let q1110 := Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ q372) q997
                          let q1111 := Cash.Proof.node q1110 q1015
                          let q1112 := Cash.Proof.node q1108 q1014
                          let q1113 := Cash.Proof.node q1111 q1097
                          have q1114 := Cash.Proof.both _ _ _ _ _ _ _ q1109 (@Cash.Proof.aj ℝ q8 q1111 q1097) (@Cash.Proof.aj ℝ q8 q1112 q1113)
                          let q1115 := Cash.Proof.node q1112 q1113
                          have q1116 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 10944120191860654394701144320303, 892849999999⟩ Cash.Proof.eps) q1115
                          have q1117 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10944120191860654394701144320303, 892849999999⟩ Cash.Proof.eps) q1115) q1101
                          have q1118 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1114 q1116) q1117
                          have q1120 := @Cash.Proof.cLeaf ℝ q8 q802 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                          have q1121 := @Cash.Proof.cLeaf ℝ q8 q841 (⟨80000, 0, 0⟩) (⟨0, 80000, 0⟩) rfl
                          have q1122 := @Cash.Proof.cLeaf ℝ q8 q370 (⟨400000000, 0, 0⟩) (⟨0, 400000000, 0⟩) rfl
                          have q1123 := @Cash.Proof.both ℝ _ q847 q858 q1032 q1105 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1121 q1122 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1124 := @Cash.Proof.left1 ℝ _ q836 q863 q1106 Cash.Proof.z q836 q1123 (@Cash.Proof.azr ℝ q8 q836)
                          let q1125 := Cash.Proof.node q836 q908
                          have q1126 := @Cash.Proof.left0 ℝ _ q864 q908 q1106 q836 q1125 q1124 (@Cash.Proof.aj ℝ q8 q836 q908)
                          have q1127 := @Cash.Proof.both ℝ _ q816 q909 q996 q1106 Cash.Proof.z q1125 q1125 q1120 q1126 (@Cash.Proof.azl ℝ q8 q1125)
                          have q1128 := @Cash.Proof.cLeaf ℝ q8 q925 (⟨320000, 0, 0⟩) (⟨0, 320000, 0⟩) rfl
                          have q1129 := @Cash.Proof.left0 ℝ _ q940 q949 q1014 Cash.Proof.z q949 q1128 (@Cash.Proof.azl ℝ q8 q949)
                          let q1130 := Cash.Proof.node q1125 q949
                          have q1131 := @Cash.Proof.both ℝ _ q916 q958 q1108 q1014 q1125 q949 q1130 q1127 q1129 (@Cash.Proof.aj ℝ q8 q1125 q949)
                          have q1132 := @Cash.Proof.cLeaf ℝ q8 q838 (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) rfl
                          have q1133 := @Cash.Proof.right1 ℝ _ q1110 q1015 q848 Cash.Proof.z q1110 q1132 (@Cash.Proof.azr ℝ q8 q1110)
                          let q1134 := Cash.Proof.node q1110 q1097
                          have q1135 := @Cash.Proof.right0 ℝ _ q1111 q1097 q848 q1110 q1134 q1133 (@Cash.Proof.aj ℝ q8 q1110 q1097)
                          have q1136 := Cash.Proof.both _ _ _ _ _ _ _ q1131 q1135 (@Cash.Proof.aj ℝ q8 q1130 q1134)
                          have q1137 := @Cash.Proof.ajs ℝ q8 q961 (Cash.Proof.leaf ⟨0, 10944120191860654394701144320303, 892849999999⟩ Cash.Proof.eps)
                          let q1138 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 10944120191860654394701144320303, 892849999999⟩ Cash.Proof.eps) q961
                          let q1139 := Cash.Proof.node q1130 q1134
                          have q1140 := Cash.Proof.both _ _ _ _ _ _ _ q1137 q1136 (@Cash.Proof.aj ℝ q8 q1138 q1139)
                          let q1141 := Cash.Proof.node q817 q1094
                          have q1142 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q817 q1094) (@Cash.Proof.aj ℝ q8 q1141 q964)
                          let q1143 := Cash.Proof.node q1141 q964
                          have q1144 := Cash.Proof.right0 _ _ _ _ _ q1142 (@Cash.Proof.aj ℝ q8 q1143 q1049)
                          have q1145 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1138 q1139) (Cash.Proof.node q1143 q1049)
                          have q1147 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨10944120191860654394701144320303, 0, 892849999999⟩) (⟨0, 10944120191860654394701144320303, 892849999999⟩) rfl
                          have q1148 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨10944120191860654394701144320303, 0, 892849999999⟩ Cash.Proof.eps) q83 (Cash.Proof.leaf
                            ⟨0, 10944120191860654394701144320303, 892849999999⟩ Cash.Proof.eps) Cash.Proof.z q83 q1147 (@Cash.Proof.azl ℝ q8 q83)
                          have q1149 := Cash.Proof.left0 _ _ _ _ _ q1148 (@Cash.Proof.aj ℝ q8 q83 q102)
                          have q1150 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q83 q102) q120
                          have q1151 := @Cash.Proof.cLeaf ℝ q8 q578 (⟨163840000, 0, 0⟩) (⟨0, 163840000, 0⟩) rfl
                          have q1152 := @Cash.Proof.left1 ℝ _ q776 q584 q835 Cash.Proof.z q776 q1151 (@Cash.Proof.azr ℝ q8 q776)
                          let q1153 := Cash.Proof.node q776 q754
                          have q1154 := @Cash.Proof.left0 ℝ _ q779 q754 q835 q776 q1153 q1152 (@Cash.Proof.aj ℝ q8 q776 q754)
                          have q1155 := Cash.Proof.left1 _ _ _ _ _ q1154 (@Cash.Proof.aj ℝ q8 q145 q1153)
                          have q1156 := @Cash.Proof.cLeaf ℝ q8 q629 (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) rfl
                          have q1157 := @Cash.Proof.cLeaf ℝ q8 q669 (⟨6400000000, 0, 0⟩) (⟨0, 6400000000, 0⟩) rfl
                          have q1158 := @Cash.Proof.cLeaf ℝ q8 q708 (⟨640000, 0, 0⟩) (⟨0, 640000, 0⟩) rfl
                          have q1159 := @Cash.Proof.both ℝ _ q675 q723 q886 q939 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1157 q1158 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1160 := @Cash.Proof.both ℝ _ q635 q748 q903 q954 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1156 q1159 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1161 := @Cash.Proof.azr ℝ q8 (Cash.Proof.node q145 q1153)
                          have q1162 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q1149 q1150) (Cash.Proof.both _ _ _ _ _ _ _ q1155 q1160 q1161) (@Cash.Proof.aj ℝ _ _ _)
                          have q1163 := @Cash.Proof.cLeaf ℝ q8 q208 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                          have q1164 := @Cash.Proof.cLeaf ℝ q8 q74 (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
                          have q1165 := @Cash.Proof.right1 ℝ _ q887 q904 q84 Cash.Proof.z q887 q1164 (@Cash.Proof.azr ℝ q8 q887)
                          have q1166 := @Cash.Proof.right1 ℝ _ q836 q908 q84 q887 (Cash.Proof.node q836 q887) q1165 (@Cash.Proof.aj ℝ q8 q836 q887)
                          have q1167 := Cash.Proof.both _ _ _ _ _ _ _ q1166 q1163 (@Cash.Proof.azr ℝ q8 (Cash.Proof.node q836 q887))
                          have q1168 := @Cash.Proof.cLeaf ℝ q8 q469 (⟨0, 40000, 0⟩) (⟨40000, 0, 0⟩) rfl
                          have q1169 := @Cash.Proof.right0 ℝ _ q1033 q1047 q601 Cash.Proof.z q1047 q1168 (@Cash.Proof.azl ℝ q8 q1047)
                          have q1170 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 315780558808899847080674, 17856⟩) (⟨315780558808899847080674, 0, 17856⟩) rfl
                          have q1171 := @Cash.Proof.both ℝ _ q601 (Cash.Proof.leaf ⟨0, 315780558808899847080674, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1052 (Cash.Proof.leaf
                            ⟨315780558808899847080674, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1047 Cash.Proof.z q1047 q1169 q1170 (@Cash.Proof.azr ℝ q8 q1047)
                          have q1172 := Cash.Proof.right0 _ _ _ _ _ q1171 (@Cash.Proof.aj ℝ q8 q1047 q1093)
                          have q1173 := @Cash.Proof.aLeaf ℝ q8 q372 (⟨0, 328320000, 0⟩) (⟨400000000, 0, 0⟩) (⟨71680000, 0, 0⟩) rfl
                          let q1174 := Cash.Proof.leaf ⟨71680000, 0, 0⟩ q372
                          have q1175 := Cash.Proof.right0 _ _ _ _ _ q1173 (@Cash.Proof.aj ℝ q8 q1174 q997)
                          have q1176 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1174 q997) (Cash.Proof.node q1047 q1093)
                          have q1177 := Cash.Proof.both _ _ _ _ _ _ _ q1167 (Cash.Proof.both _ _ _ _ _ _ _ q1175 q1172 q1176) (@Cash.Proof.aj ℝ _ _ _)
                          have q1178 := Cash.Proof.both _ _ _ _ _ _ _ q1162 q1177 (@Cash.Proof.aj ℝ _ _ _)
                          let q1179 := Cash.Proof.node q950 q664
                          have q1180 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q664 q950) (@Cash.Proof.aj ℝ q8 q1179 q146)
                          let q1181 := Cash.Proof.node q103 q859
                          let q1182 := Cash.Proof.node q1179 q146
                          have q1183 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q103 q859) q1180 (@Cash.Proof.aj ℝ q8 q1181 q1182)
                          let q1184 := Cash.Proof.node q1181 q1182
                          have q1185 := Cash.Proof.right1 _ _ _ _ _ q1183 (@Cash.Proof.aj ℝ q8 q1141 q1184)
                          have q1186 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1141 q1184) (Cash.Proof.node q1049 q742)
                          have q1187 := Cash.Proof.both _ _ _ _ _ _ _ q1185 (@Cash.Proof.ajs ℝ q8 q742 q1049) q1186
                          have q1188 := Cash.Proof.both _ _ _ _ _ _ _ q1178 q1187 (@Cash.Proof.aj ℝ _ _ _)
                          have q1191 := Cash.Proof.left1 _ _ _ _ _ q809 (@Cash.Proof.azr ℝ q8 q205)
                          have q1194 := fun (q1192 : Cash.L.D q203 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q203) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q207) q557 q559 _ _ 5 _ q1192
                            (Cash.L.refute _ _ q535) q556 (@Cash.L.topD ℝ q8 q209) rfl
                          have q1195 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normNeg ℝ _ _ q203 _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast q3.n)) q552)
                            (@Cash.Proof.ajs ℝ _ _ _)) (And.left (And.right q549))
                          let q1196 := Cash.Proof.pre q9 1 Cash.Proof.eps
                          have q1197 := @Cash.Proof.cLeaf ℝ q8 q1196 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1198 := Cash.Proof.both _ _ _ _ _ _ _ q554 q1197 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1199 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q9) (@Cash.Proof.normAtom ℝ q8 (Real.log q9))
                          have q1200 := @Cash.Proof.cLeaf ℝ q8 q1196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1201 := @Cash.Proof.left1 ℝ _ q203 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1196) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1196) Cash.Proof.z q203 q1200 (@Cash.Proof.azr ℝ q8 q203)
                          have q1202 := @Cash.L.topD ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1196)
                          have q1204 := fun (q1190 : Cash.L.D (Cash.Proof.node q205 q805) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q203) q1199 q1201 q1191 _ _ 6 _ (Cash.L.refute _ _ q1194) q1202
                            (Cash.L.negD _ _ 5 q1198 (Cash.L.packD _ _ q1195)) q1190 (@Eq.refl Bool true)
                          have q1205 := @Cash.Proof.cLeaf ℝ q8 q204 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1206 := Cash.Proof.both _ _ _ _ _ _ _ q1205 q809 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1207 := Cash.L.negD _ _ _ q1206 (Cash.L.refute _ _ q1204)
                          have q1208 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q204) q811) Cash.Proof.Kind.ge q1207
                          have q1209 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q204) rfl
                          have q1210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q799) rfl
                          have q1211 := Cash.Proof.mulL _ _ _ _ _ _ q1209 q1210 (@Cash.Proof.aj ℝ _ _ _)
                          have q1212 := Cash.Proof.hmul _ _ _ _ _ q1208 (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) q1211
                          let q1213 := Cash.Proof.pre (Cash.L.Lg q220) 1 Cash.Proof.eps
                          have q1214 := @Cash.Proof.aLeaf ℝ q8 q1213 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1215 := @Cash.Proof.cLeaf ℝ q8 q1213 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q1216 := Cash.Proof.pre (Cash.L.Lg q218) 1 Cash.Proof.eps
                          let q1217 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1216
                          have q1218 := Cash.Proof.left1 _ _ _ _ _ q1215 (@Cash.Proof.azr ℝ q8 q1217)
                          have q1219 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q220) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q218) q515 q1214 q1218
                          have q1220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1216) (@Eq.refl Bool true)
                          have q1221 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q8 q1213) (@Eq.refl Bool true)
                          let q1222 := Cash.Proof.leaf ⟨64, 0, 0⟩ q1216
                          let q1223 := Cash.Proof.leaf ⟨0, 128, 0⟩ q1213
                          have q1224 := Cash.Proof.mulL _ _ _ _ _ _ q1220 q1221 (@Cash.Proof.aj ℝ q8 q1222 q1223)
                          have q1225 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1219)) q1224
                          have q1226 := @Cash.Proof.aLeaf ℝ q8 q872 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1227 := @Cash.Proof.cLeaf ℝ q8 q872 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q1228 := Cash.Proof.pre (Cash.L.Lg q279) 1 Cash.Proof.eps
                          let q1229 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1228
                          have q1230 := Cash.Proof.left0 _ _ _ _ _ q1227 (@Cash.Proof.azl ℝ q8 q1229)
                          have q1231 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q281) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q279) q345 q1226 q1230
                          have q1232 := @Cash.Proof.cLeaf ℝ q8 q1228 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1233 := Cash.Proof.both _ _ _ _ _ _ _ q1227 q1232 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1234 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q872) rfl
                          have q1235 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1228) rfl
                          have q1236 := Cash.Proof.mulL _ _ _ _ _ _ q1234 q1235 (@Cash.Proof.aj ℝ _ q873 _)
                          have q1237 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1236 (Cash.L.negD _ _ 4 q1233 (Cash.L.packD _ _ q1231))
                          have q1238 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q873 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1228)) Cash.Proof.Kind.eq q1237
                          have q1239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3200000000, 0⟩) (⟨0, 3200000000, 0⟩) (@Cash.Proof.epsR ℝ q8 q872) rfl
                          have q1240 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3200000000, 0⟩) (⟨1600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1228) rfl
                          have q1241 := Cash.Proof.mulL _ _ _ _ _ _ q1239 q1240 (@Cash.Proof.aj ℝ _ _ _)
                          have q1242 := Cash.Proof.hadd _ _ _ _ _ q1225 (Cash.Proof.heqMul _ _ _ q1238 q1241) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q1222 q1223 _ _ _ (@Cash.Proof.aj ℝ _ q1222 _)
                            (@Cash.Proof.aj ℝ _ _ q1223)) (@Cash.Proof.aj ℝ _ _ _))
                          have q1243 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1212 q1242 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right0 ℝ _ _ q1223 _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                            (@Cash.Proof.aj ℝ _ _ q1223)) (@Cash.Proof.aj ℝ _ _ _))
                          let q1245 := Cash.Proof.node (Cash.Proof.node q191 q471) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1084)
                          have q1246 := @Cash.Proof.cLeaf ℝ q8 q190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1247 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q190) (Cash.Proof.leaf ⟨0, 1, 0⟩ q172) q191 q471 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1246 q644 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1248 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1084)
                          have q1249 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q184) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q169) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q230) q491
                            (@Cash.Proof.aj ℝ q8 q191 q471) (Cash.Proof.left0 _ _ _ _ _ q1247 q1248)
                          have q1250 := @Cash.L.weaken ℝ _ q230 1 3 rfl (Cash.L.refute _ _ q493)
                          have q1251 := @Cash.Proof.cLeaf ℝ q8 q1084 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1252 := @Cash.Proof.cLeaf ℝ q8 q190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1253 := @Cash.Proof.both ℝ _ q191 q471 (Cash.Proof.leaf ⟨0, 1, 0⟩ q190) (Cash.Proof.leaf ⟨0, 1, 0⟩ q172) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1252 q651 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1254 := Cash.Proof.both _ _ _ _ _ _ _ q1253 q1251 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1256 := fun (q1244 : Cash.L.D q1245 3) => Cash.L.orClash _ _ _ _ q1249 q1250 (Cash.L.negD _ _ _ q1254 q1244)
                          have q1257 := @Cash.L.unpackD ℝ q8 q1245 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1256)
                          have q1258 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1084) rfl
                          have q1259 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q8 q190) rfl
                          have q1260 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q8 q172) rfl
                          let q1261 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q190
                          let q1262 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q172
                          have q1263 := Cash.Proof.mulL _ _ _ _ _ _ q1259 q1260 (@Cash.Proof.aj ℝ q8 q1261 q1262)
                          let q1264 := Cash.Proof.leaf ⟨2048, 0, 0⟩ q1084
                          have q1265 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1261 q1262) q1264
                          have q1266 := Cash.Proof.heqMul _ _ _ q1257 (Cash.Proof.mulL _ _ _ _ _ _ q1263 q1258 q1265)
                          let q1267 := Cash.Proof.leaf ⟨0, 4, 0⟩ q204
                          let q1268 := Cash.Proof.node q1261 q1267
                          have q1269 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1267 q1261) (@Cash.Proof.aj ℝ q8 q1268 q1262)
                          let q1270 := Cash.Proof.node q1268 q1262
                          let q1271 := Cash.Proof.leaf ⟨0, 3200000000, 0⟩ q872
                          have q1272 := Cash.Proof.left0 _ _ _ _ _ q1269 (@Cash.Proof.aj ℝ q8 q1270 q1271)
                          let q1273 := Cash.Proof.leaf ⟨4, 0, 0⟩ q799
                          let q1274 := Cash.Proof.node q1273 (Cash.Proof.node q1222 (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ q1228))
                          let q1275 := Cash.Proof.node q1274 q1264
                          have q1276 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1274 q1264) (@Cash.Proof.aj ℝ q8 q1275 q1223)
                          have q1277 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1270 q1271) (Cash.Proof.node q1275 q1223)
                          have q1278 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1243 q1266 (Cash.Proof.both _ _ _ _ _ _ _ q1272 q1276 q1277)
                          let q1279 := Cash.Proof.pre (Cash.L.Lg q216) 1 Cash.Proof.eps
                          have q1280 := @Cash.Proof.aLeaf ℝ q8 q1279 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1281 := @Cash.Proof.cLeaf ℝ q8 q1279 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1282 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q93)
                          have q1283 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q216) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q89) q523 q1280 (Cash.Proof.left1 _ _ _ _ _ q1281 q1282)
                          have q1284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q93) rfl
                          have q1285 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q8 q1279) (@Eq.refl Bool true)
                          let q1286 := Cash.Proof.leaf ⟨32, 0, 0⟩ q93
                          let q1287 := Cash.Proof.leaf ⟨0, 64, 0⟩ q1279
                          have q1288 := Cash.Proof.mulL _ _ _ _ _ _ q1284 q1285 (@Cash.Proof.aj ℝ q8 q1286 q1287)
                          have q1289 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1283)) q1288
                          have q1290 := @Cash.Proof.aLeaf ℝ q8 q1228 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1291 := @Cash.Proof.cLeaf ℝ q8 q1228 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1292 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q851)
                          have q1293 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q279) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q277) q349 q1290 (Cash.Proof.left0 _ _ _ _ _ q1291 q1292)
                          have q1294 := @Cash.Proof.cLeaf ℝ q8 q851 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1295 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1228) (Cash.Proof.leaf ⟨1, 0, 0⟩ q851) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1228) (Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q851) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1291 q1294 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1296 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1228) rfl
                          have q1297 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q851) rfl
                          let q1298 := Cash.Proof.leaf ⟨0, 1, 1⟩ q851
                          have q1299 := Cash.Proof.mulL _ _ _ _ _ _ q1296 q1297 (@Cash.Proof.aj ℝ q8 q1229 q1298)
                          have q1300 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1299 (Cash.L.negD _ _ 4 q1295 (Cash.L.packD _ _ q1293))
                          have q1301 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q1229 q1298) Cash.Proof.Kind.eq q1300
                          have q1302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1600000000, 0⟩) (⟨0, 1600000000, 0⟩) (@Cash.Proof.epsR ℝ q8 q1228) rfl
                          have q1303 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1600000000, 0⟩) (⟨800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q851) rfl
                          let q1304 := Cash.Proof.leaf ⟨0, 1600000000, 0⟩ q1228
                          let q1305 := Cash.Proof.leaf ⟨800000000, 0, 0⟩ q851
                          have q1306 := Cash.Proof.mulL _ _ _ _ _ _ q1302 q1303 (@Cash.Proof.aj ℝ q8 q1304 q1305)
                          have q1307 := Cash.Proof.hadd _ _ _ _ _ q1289 (Cash.Proof.heqMul _ _ _ q1301 q1306) (@Cash.Proof.left0 ℝ _ q1286 q1287 _ _ _ (@Cash.Proof.right1 ℝ _ q1304 q1305 q1286 _ _ (@Cash.Proof.aj ℝ _ q1286 q1305)
                            (@Cash.Proof.aj ℝ _ q1304 _)) (@Cash.Proof.aj ℝ _ _ q1287))
                          let q1308 := Cash.Proof.pre (Cash.L.Lg q260) 1 Cash.Proof.eps
                          have q1309 := @Cash.Proof.aLeaf ℝ q8 q1308 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1310 := @Cash.Proof.cLeaf ℝ q8 q1308 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q1311 := Cash.Proof.pre (Cash.L.Lg q258) 1 Cash.Proof.eps
                          let q1312 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1311
                          have q1313 := Cash.Proof.left1 _ _ _ _ _ q1310 (@Cash.Proof.azr ℝ q8 q1312)
                          have q1314 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q260) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q258) q406 q1309 q1313
                          have q1315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240000, 0, 0⟩) (⟨10240000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1311) (@Eq.refl Bool true)
                          have q1316 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 20480000, 0⟩) (@Cash.Proof.epsR ℝ q8 q1308) (@Eq.refl Bool true)
                          let q1317 := Cash.Proof.leaf ⟨10240000, 0, 0⟩ q1311
                          let q1318 := Cash.Proof.leaf ⟨0, 20480000, 0⟩ q1308
                          have q1319 := Cash.Proof.mulL _ _ _ _ _ _ q1315 q1316 (@Cash.Proof.aj ℝ q8 q1317 q1318)
                          have q1320 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1314)) q1319
                          have q1321 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1307 q1320 (@Cash.Proof.both ℝ _ _ q1287 q1317 q1318 _ _ _ (@Cash.Proof.left1 ℝ _ q1304 _ q1317 _ _ (@Cash.Proof.aj ℝ _ _ q1317)
                            (@Cash.Proof.aj ℝ _ q1304 _)) (@Cash.Proof.ajs ℝ _ q1287 q1318) (@Cash.Proof.aj ℝ _ _ _))
                          have q1322 := @Cash.Proof.aLeaf ℝ q8 q96 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1323 := @Cash.Proof.cLeaf ℝ q8 q96 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1324 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q942)
                          have q1325 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q90) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q212) q529 q1322 (Cash.Proof.left0 _ _ _ _ _ q1323 q1324)
                          have q1326 := @Cash.Proof.cLeaf ℝ q8 q942 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1327 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q96) (Cash.Proof.leaf ⟨1, 0, 0⟩ q942) (Cash.Proof.leaf ⟨2, 0, 0⟩ q96) (Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q942) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1323 q1326 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1328 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q96) rfl
                          have q1329 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q942) rfl
                          let q1330 := Cash.Proof.leaf ⟨0, 1, 1⟩ q942
                          have q1331 := Cash.Proof.mulL _ _ _ _ _ _ q1328 q1329 (@Cash.Proof.aj ℝ q8 q97 q1330)
                          have q1332 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1331 (Cash.L.negD _ _ 4 q1327 (Cash.L.packD _ _ q1325))
                          have q1333 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q97 q1330) Cash.Proof.Kind.eq q1332
                          have q1334 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q8 q96) rfl
                          have q1335 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q942) rfl
                          let q1336 := Cash.Proof.leaf ⟨0, 16, 0⟩ q96
                          let q1337 := Cash.Proof.leaf ⟨8, 0, 0⟩ q942
                          have q1338 := Cash.Proof.mulL _ _ _ _ _ _ q1334 q1335 (@Cash.Proof.aj ℝ q8 q1336 q1337)
                          have q1339 := @Cash.Proof.aLeaf ℝ q8 q114 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1340 := @Cash.Proof.cLeaf ℝ q8 q114 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1341 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q114) q641 (Cash.Proof.leaf ⟨2, 0, 0⟩ q114) Cash.Proof.z q641 q1340 (@Cash.Proof.azl ℝ q8 q641)
                          have q1342 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q108) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q234) q481 q1339 q1341
                          have q1343 := Cash.Proof.both _ _ _ _ _ _ _ q1340 q650 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1344 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q114) rfl
                          have q1345 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q640) rfl
                          let q1346 := Cash.Proof.leaf ⟨0, 1, 1⟩ q640
                          have q1347 := Cash.Proof.mulL _ _ _ _ _ _ q1344 q1345 (@Cash.Proof.aj ℝ q8 q115 q1346)
                          have q1348 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1347 (Cash.L.negD _ _ 4 q1343 (Cash.L.packD _ _ q1342))
                          have q1349 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q115 q1346) Cash.Proof.Kind.eq q1348
                          have q1350 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ q8 q114) rfl
                          have q1351 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q640) rfl
                          let q1352 := Cash.Proof.leaf ⟨0, 8192, 0⟩ q114
                          let q1353 := Cash.Proof.leaf ⟨4096, 0, 0⟩ q640
                          have q1354 := Cash.Proof.mulL _ _ _ _ _ _ q1350 q1351 (@Cash.Proof.aj ℝ q8 q1352 q1353)
                          have q1355 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1333 q1338) (Cash.Proof.heqMul _ _ _ q1349 q1354) (@Cash.Proof.both ℝ _ q1336 q1337 q1352 q1353 _ _ _ (@Cash.Proof.aj ℝ _ q1336 q1352)
                            (@Cash.Proof.aj ℝ _ q1337 q1353) (@Cash.Proof.aj ℝ _ _ _))
                          let q1356 := Cash.Proof.pre (Cash.L.Lg q226) 1 Cash.Proof.eps
                          have q1357 := @Cash.Proof.aLeaf ℝ q8 q1356 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1358 := @Cash.Proof.cLeaf ℝ q8 q1356 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q1359 := Cash.Proof.pre (Cash.L.Lg q224) 1 Cash.Proof.eps
                          let q1360 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1359
                          have q1361 := Cash.Proof.left1 _ _ _ _ _ q1358 (@Cash.Proof.azr ℝ q8 q1360)
                          have q1362 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q226) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q224) q503 q1357 q1361
                          have q1363 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1359) (@Eq.refl Bool true)
                          have q1364 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q8 q1356) (@Eq.refl Bool true)
                          let q1365 := Cash.Proof.leaf ⟨512, 0, 0⟩ q1359
                          let q1366 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1356
                          have q1367 := Cash.Proof.mulL _ _ _ _ _ _ q1363 q1364 (@Cash.Proof.aj ℝ q8 q1365 q1366)
                          have q1368 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1362)) q1367
                          have q1369 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1355 q1368 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q1365 q1366 _ _ _ (@Cash.Proof.aj ℝ _ _ q1365) (@Cash.Proof.aj ℝ _ _ q1366))
                            (@Cash.Proof.aj ℝ _ _ _))
                          let q1371 := Cash.Proof.pre (Cash.L.Lg q264) 1 Cash.Proof.eps
                          let q1372 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1371
                          let q1373 := Cash.Proof.node q373 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q136) q1372)
                          have q1374 := @Cash.Proof.cLeaf ℝ q8 q1371 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q1375 := Cash.Proof.leaf ⟨1, 0, 0⟩ q136
                          have q1376 := Cash.Proof.left1 _ _ _ _ _ q1374 (@Cash.Proof.azr ℝ q8 q1375)
                          have q1377 := Cash.Proof.both _ _ _ _ _ _ _ q376 q1376 (@Cash.Proof.azl ℝ q8 q1375)
                          have q1378 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q264) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q271) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q132) q396
                            (@Cash.Proof.ajs ℝ q8 q1372 q373) q1377
                          have q1379 := @Cash.L.weaken ℝ _ q132 1 3 rfl (Cash.L.refute _ _ q398)
                          have q1380 := @Cash.Proof.cLeaf ℝ q8 q372 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1381 := @Cash.Proof.cLeaf ℝ q8 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1382 := @Cash.Proof.cLeaf ℝ q8 q1371 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1383 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q136) q1372 q1375 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1371) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1381 q1382 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1384 := Cash.Proof.both _ _ _ _ _ _ _ q1380 q1383 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1386 := fun (q1370 : Cash.L.D q1373 3) => Cash.L.orClash _ _ _ _ q1378 q1379 (Cash.L.negD _ _ _ q1384 q1370)
                          have q1387 := @Cash.L.unpackD ℝ q8 q1373 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1386)
                          have q1388 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40960000, 0⟩) (⟨0, 40960000, 0⟩) (@Cash.Proof.epsR ℝ q8 q372) rfl
                          have q1389 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 40960000, 0⟩) (⟨40960000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q136) rfl
                          have q1390 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40960000, 0⟩) (⟨0, 40960000, 0⟩) (@Cash.Proof.epsR ℝ q8 q1371) rfl
                          let q1391 := Cash.Proof.leaf ⟨40960000, 0, 0⟩ q136
                          let q1392 := Cash.Proof.leaf ⟨0, 40960000, 0⟩ q1371
                          have q1393 := Cash.Proof.mulL _ _ _ _ _ _ q1389 q1390 (@Cash.Proof.aj ℝ q8 q1391 q1392)
                          let q1394 := Cash.Proof.leaf ⟨0, 40960000, 0⟩ q372
                          have q1395 := @Cash.Proof.aj ℝ q8 q1394 (Cash.Proof.node q1391 q1392)
                          have q1396 := Cash.Proof.heqMul _ _ _ q1387 (Cash.Proof.mulL _ _ _ _ _ _ q1388 q1393 q1395)
                          have q1397 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1369 q1396 (@Cash.Proof.both ℝ _ _ _ q1394 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q1394) (@Cash.Proof.both ℝ _ _ q1366 q1391 q1392 _ _ _ (@Cash.Proof.aj ℝ _ _ q1391)
                            (@Cash.Proof.aj ℝ _ q1366 q1392) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                          let q1398 := Cash.Proof.node q1286 q1305
                          let q1399 := Cash.Proof.node q1398 q1317
                          let q1400 := Cash.Proof.node q1337 q1353
                          let q1401 := Cash.Proof.node (Cash.Proof.node q1400 q1365) q1391
                          let q1402 := Cash.Proof.node q1399 q1401
                          have q1403 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1399 q1401) (@Cash.Proof.aj ℝ q8 q1304 q1402)
                          let q1404 := Cash.Proof.node q1318 q1366
                          let q1405 := Cash.Proof.node q1392 q1287
                          have q1406 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1318 q1366) (@Cash.Proof.ajs ℝ q8 q1287 q1392) (@Cash.Proof.aj ℝ q8 q1404 q1405)
                          let q1407 := Cash.Proof.node q1304 q1402
                          let q1408 := Cash.Proof.node q1404 q1405
                          have q1409 := Cash.Proof.both _ _ _ _ _ _ _ q1403 q1406 (@Cash.Proof.aj ℝ q8 q1407 q1408)
                          let q1410 := Cash.Proof.node q1336 q1352
                          have q1411 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1410 q1394) (Cash.Proof.node q1407 q1408)
                          have q1412 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1321 q1397 (Cash.Proof.right1 _ _ _ _ _ q1409 q1411)
                          have q1413 := @Cash.Proof.cLeaf ℝ q8 q1228 (⟨1600000000, 0, 0⟩) (⟨0, 1600000000, 0⟩) rfl
                          have q1414 := @Cash.Proof.left1 ℝ _ q1222 (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ q1228) q1304 Cash.Proof.z q1222 q1413 (@Cash.Proof.azr ℝ q8 q1222)
                          have q1415 := Cash.Proof.left1 _ _ _ _ _ q1414 (@Cash.Proof.aj ℝ q8 q1273 q1222)
                          let q1416 := Cash.Proof.node q1273 q1222
                          have q1417 := Cash.Proof.left0 _ _ _ _ _ q1415 (@Cash.Proof.aj ℝ q8 q1416 q1264)
                          let q1418 := Cash.Proof.node q1416 q1264
                          have q1419 := Cash.Proof.right0 _ _ _ _ _ q1417 (@Cash.Proof.aj ℝ q8 q1418 q1402)
                          let q1420 := Cash.Proof.node q1223 q1366
                          have q1421 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1223 q1366) (@Cash.Proof.aj ℝ q8 q1318 q1420)
                          let q1422 := Cash.Proof.node q1318 q1420
                          have q1423 := Cash.Proof.right0 _ _ _ _ _ q1421 (@Cash.Proof.aj ℝ q8 q1422 q1405)
                          let q1424 := Cash.Proof.node q1418 q1402
                          let q1425 := Cash.Proof.node q1422 q1405
                          have q1426 := Cash.Proof.both _ _ _ _ _ _ _ q1419 q1423 (@Cash.Proof.aj ℝ q8 q1424 q1425)
                          let q1427 := Cash.Proof.node q1410 q1270
                          let q1428 := Cash.Proof.node q1271 q1394
                          have q1429 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1270 q1410) (@Cash.Proof.aj ℝ q8 q1271 q1394) (@Cash.Proof.aj ℝ q8 q1427 q1428)
                          have q1430 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1427 q1428) (Cash.Proof.node q1424 q1425)
                          have q1431 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1278 q1412 (Cash.Proof.both _ _ _ _ _ _ _ q1429 q1426 q1430)
                          let q1433 := Cash.Proof.node (Cash.Proof.node q140 q373) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1308)
                          have q1434 := @Cash.Proof.cLeaf ℝ q8 q139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1435 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q139) q379 q140 q373 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1434 q376 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1436 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1308)
                          have q1437 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q133) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q271) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q260) q402
                            (@Cash.Proof.aj ℝ q8 q140 q373) (Cash.Proof.left0 _ _ _ _ _ q1435 q1436)
                          have q1438 := @Cash.L.weaken ℝ _ q260 1 3 rfl (Cash.L.refute _ _ q404)
                          have q1439 := @Cash.Proof.cLeaf ℝ q8 q1308 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1440 := @Cash.Proof.cLeaf ℝ q8 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1441 := @Cash.Proof.both ℝ _ q140 q373 (Cash.Proof.leaf ⟨0, 1, 0⟩ q139) q379 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1440 q1380 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1442 := Cash.Proof.both _ _ _ _ _ _ _ q1441 q1439 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1444 := fun (q1432 : Cash.L.D q1433 3) => Cash.L.orClash _ _ _ _ q1437 q1438 (Cash.L.negD _ _ _ q1442 q1432)
                          have q1445 := @Cash.L.unpackD ℝ q8 q1433 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1444)
                          have q1446 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 20480000, 0⟩) (⟨20480000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1308) rfl
                          have q1447 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20480000, 0⟩) (⟨0, 20480000, 0⟩) (@Cash.Proof.epsR ℝ q8 q139) rfl
                          have q1448 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20480000, 0⟩) (⟨0, 20480000, 0⟩) (@Cash.Proof.epsR ℝ q8 q372) rfl
                          let q1449 := Cash.Proof.leaf ⟨0, 20480000, 0⟩ q139
                          let q1450 := Cash.Proof.leaf ⟨0, 20480000, 0⟩ q372
                          have q1451 := Cash.Proof.mulL _ _ _ _ _ _ q1447 q1448 (@Cash.Proof.aj ℝ q8 q1449 q1450)
                          let q1452 := Cash.Proof.leaf ⟨20480000, 0, 0⟩ q1308
                          have q1453 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1449 q1450) q1452
                          have q1454 := Cash.Proof.heqMul _ _ _ q1445 (Cash.Proof.mulL _ _ _ _ _ _ q1451 q1446 q1453)
                          have q1455 := @Cash.Proof.aLeaf ℝ q8 q982 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1456 := @Cash.Proof.cLeaf ℝ q8 q982 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          let q1457 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                          have q1458 := Cash.Proof.left0 _ _ _ _ _ q1456 (@Cash.Proof.azl ℝ q8 q1457)
                          have q1459 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q978) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q16) q23 q1455 q1458
                          have q1460 := @Cash.Proof.cLeaf ℝ q8 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1461 := Cash.Proof.both _ _ _ _ _ _ _ q1456 q1460 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1462 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q982) rfl
                          have q1463 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q17) rfl
                          have q1464 := Cash.Proof.mulL _ _ _ _ _ _ q1462 q1463 (@Cash.Proof.aj ℝ _ q983 _)
                          have q1465 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1464 (Cash.L.negD _ _ 4 q1461 (Cash.L.packD _ _ q1459))
                          have q1466 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q983 (Cash.Proof.leaf ⟨0, 1, 1⟩ q17)) Cash.Proof.Kind.eq q1465
                          have q1467 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q982) rfl
                          have q1468 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q17) rfl
                          have q1469 := Cash.Proof.mulL _ _ _ _ _ _ q1467 q1468 (@Cash.Proof.aj ℝ _ _ _)
                          have q1470 := @Cash.Proof.aLeaf ℝ q8 q17 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1471 := @Cash.Proof.cLeaf ℝ q8 q17 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1472 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q17) q1049 (Cash.Proof.leaf ⟨2, 0, 0⟩ q17) Cash.Proof.z q1049 q1471 (@Cash.Proof.azl ℝ q8 q1049)
                          have q1473 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q16) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q25) q21 q1470 q1472
                          have q1474 := @Cash.Proof.cLeaf ℝ q8 q1036 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1475 := Cash.Proof.both _ _ _ _ _ _ _ q1471 q1474 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1476 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q17) rfl
                          have q1477 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1036) rfl
                          have q1478 := Cash.Proof.mulL _ _ _ _ _ _ q1476 q1477 (@Cash.Proof.aj ℝ _ q1457 _)
                          have q1479 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1478 (Cash.L.negD _ _ 4 q1475 (Cash.L.packD _ _ q1473))
                          have q1480 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q1457 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1036)) Cash.Proof.Kind.eq q1479
                          have q1481 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q17) rfl
                          have q1482 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q1036) rfl
                          have q1483 := Cash.Proof.mulL _ _ _ _ _ _ q1481 q1482 (@Cash.Proof.aj ℝ _ _ q1037)
                          have q1484 := @Cash.Proof.aLeaf ℝ q8 q17 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q1485 := Cash.Proof.node q1457 q1037
                          have q1486 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q17) q1037 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q1457 q1485 q1484 (@Cash.Proof.aj ℝ q8 q1457 q1037)
                          let q1487 := Cash.Proof.leaf ⟨2, 0, 0⟩ q982
                          have q1488 := Cash.Proof.left1 _ _ _ _ _ q1486 (@Cash.Proof.aj ℝ q8 q1487 q1485)
                          have q1489 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1466 q1469) (Cash.Proof.heqMul _ _ _ q1480 q1483) q1488
                          have q1490 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1454 q1489 (@Cash.Proof.both ℝ _ _ q1452 q1487 q1485 _ _ _ (@Cash.Proof.left1 ℝ _ q1449 q1450 q1487 _ _ (@Cash.Proof.aj ℝ _ q1450 q1487)
                            (@Cash.Proof.aj ℝ _ q1449 _)) (@Cash.Proof.aj ℝ _ q1452 q1485) (@Cash.Proof.aj ℝ _ _ _))
                          let q1491 := Cash.Proof.pre (Cash.L.Lg q222) 1 Cash.Proof.eps
                          have q1492 := @Cash.Proof.aLeaf ℝ q8 q1491 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1493 := @Cash.Proof.cLeaf ℝ q8 q1491 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1494 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1213)
                          have q1495 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q222) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q220) q511 q1492 (Cash.Proof.left1 _ _ _ _ _ q1493 q1494)
                          have q1496 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1213) rfl
                          have q1497 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q8 q1491) (@Eq.refl Bool true)
                          let q1498 := Cash.Proof.leaf ⟨128, 0, 0⟩ q1213
                          have q1499 := @Cash.Proof.aj ℝ q8 q1498 (Cash.Proof.leaf ⟨0, 256, 0⟩ q1491)
                          have q1500 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1495)) (Cash.Proof.mulL _ _ _ _ _ _ q1496 q1497 q1499)
                          let q1502 := Cash.Proof.node (Cash.Proof.node q471 q1088) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1356)
                          have q1503 := @Cash.Proof.cLeaf ℝ q8 q1087 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1504 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q172) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1087) q471 q1088 Cash.Proof.z Cash.Proof.z Cash.Proof.z q644 q1503 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1505 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1356)
                          have q1506 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q228) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q169) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q226) q499
                            (@Cash.Proof.ajs ℝ q8 q1088 q471) (Cash.Proof.left0 _ _ _ _ _ q1504 q1505)
                          have q1507 := @Cash.L.weaken ℝ _ q226 1 3 rfl (Cash.L.refute _ _ q501)
                          have q1508 := @Cash.Proof.cLeaf ℝ q8 q1356 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1509 := @Cash.Proof.cLeaf ℝ q8 q1087 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1510 := @Cash.Proof.both ℝ _ q471 q1088 (Cash.Proof.leaf ⟨0, 1, 0⟩ q172) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1087) Cash.Proof.z Cash.Proof.z Cash.Proof.z q651 q1509 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1511 := Cash.Proof.both _ _ _ _ _ _ _ q1510 q1508 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1513 := fun (q1501 : Cash.L.D q1502 3) => Cash.L.orClash _ _ _ _ q1506 q1507 (Cash.L.negD _ _ _ q1511 q1501)
                          have q1514 := @Cash.L.unpackD ℝ q8 q1502 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1513)
                          have q1515 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1356) rfl
                          have q1516 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q8 q172) rfl
                          have q1517 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q8 q1087) rfl
                          let q1518 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q172
                          let q1519 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1087
                          have q1520 := Cash.Proof.mulL _ _ _ _ _ _ q1516 q1517 (@Cash.Proof.aj ℝ q8 q1518 q1519)
                          let q1521 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1356
                          have q1522 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1518 q1519) q1521
                          have q1523 := Cash.Proof.heqMul _ _ _ q1514 (Cash.Proof.mulL _ _ _ _ _ _ q1520 q1515 q1522)
                          have q1524 := Cash.Proof.hadd _ _ _ _ _ q1500 q1523 (@Cash.Proof.right1 ℝ _ _ q1521 _ _ _ (@Cash.Proof.left0 ℝ _ q1498 _ q1521 _ _ (@Cash.Proof.aj ℝ _ q1498 q1521) (@Cash.Proof.aj ℝ _ _ _))
                            (@Cash.Proof.aj ℝ _ _ _))
                          have q1525 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1490 q1524 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q1449 _ q1518 q1519 _ _ _ (@Cash.Proof.aj ℝ _ q1449 q1518)
                            (@Cash.Proof.aj ℝ _ _ q1519) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                          have q1526 := @Cash.Proof.aLeaf ℝ q8 q821 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1527 := @Cash.Proof.cLeaf ℝ q8 q821 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1528 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q821) q1372 (Cash.Proof.leaf ⟨2, 0, 0⟩ q821) Cash.Proof.z q1372 q1527 (@Cash.Proof.azl ℝ q8 q1372)
                          have q1529 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q266) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q264) q392 q1526 q1528
                          have q1530 := Cash.Proof.both _ _ _ _ _ _ _ q1527 q1382 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1531 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q821) rfl
                          have q1532 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1371) rfl
                          have q1533 := Cash.Proof.mulL _ _ _ _ _ _ q1531 q1532 (@Cash.Proof.aj ℝ _ q822 _)
                          have q1534 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1533 (Cash.L.negD _ _ 4 q1530 (Cash.L.packD _ _ q1529))
                          have q1535 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q822 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1371)) Cash.Proof.Kind.eq q1534
                          have q1536 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81920000, 0⟩) (⟨0, 81920000, 0⟩) (@Cash.Proof.epsR ℝ q8 q821) rfl
                          have q1537 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 81920000, 0⟩) (⟨40960000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1371) rfl
                          have q1538 := Cash.Proof.mulL _ _ _ _ _ _ q1536 q1537 (@Cash.Proof.aj ℝ _ _ _)
                          let q1540 := Cash.Proof.node q471 (Cash.Proof.node q1217 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1279))
                          have q1541 := @Cash.Proof.cLeaf ℝ q8 q1216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1542 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1279)
                          have q1543 := Cash.Proof.both _ _ _ _ _ _ _ q644 (Cash.Proof.left0 _ _ _ _ _ q1541 q1542) q1542
                          have q1544 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q218) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q169) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q216) q519
                            (@Cash.Proof.ajs ℝ q8 q1217 q471) q1543
                          have q1545 := @Cash.L.weaken ℝ _ q216 1 3 rfl (Cash.L.refute _ _ q521)
                          have q1546 := @Cash.Proof.cLeaf ℝ q8 q1216 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1547 := @Cash.Proof.cLeaf ℝ q8 q1279 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1548 := @Cash.Proof.both ℝ _ q1217 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1279) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1216) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1279) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1546 q1547
                            (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1549 := Cash.Proof.both _ _ _ _ _ _ _ q651 q1548 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1551 := fun (q1539 : Cash.L.D q1540 3) => Cash.L.orClash _ _ _ _ q1544 q1545 (Cash.L.negD _ _ _ q1549 q1539)
                          have q1552 := @Cash.L.unpackD ℝ q8 q1540 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1551)
                          have q1553 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q8 q172) rfl
                          have q1554 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q8 q1216) rfl
                          have q1555 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1279) rfl
                          let q1556 := Cash.Proof.leaf ⟨0, 64, 0⟩ q1216
                          let q1557 := Cash.Proof.leaf ⟨64, 0, 0⟩ q1279
                          have q1558 := Cash.Proof.mulL _ _ _ _ _ _ q1554 q1555 (@Cash.Proof.aj ℝ q8 q1556 q1557)
                          have q1559 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 64, 0⟩ q172) (Cash.Proof.node q1556 q1557)
                          have q1560 := Cash.Proof.heqMul _ _ _ q1552 (Cash.Proof.mulL _ _ _ _ _ _ q1553 q1558 q1559)
                          have q1561 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1535 q1538) q1560 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right1 ℝ _ q1556 q1557 _ _ _
                            (@Cash.Proof.aj ℝ _ _ q1557) (@Cash.Proof.aj ℝ _ q1556 _)) (@Cash.Proof.aj ℝ _ _ _))
                          have q1562 := @Cash.Proof.aLeaf ℝ q8 q1359 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1563 := @Cash.Proof.cLeaf ℝ q8 q1359 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1564 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1491)
                          have q1565 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q224) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q222) q507 q1562 (Cash.Proof.left0 _ _ _ _ _ q1563 q1564)
                          have q1566 := @Cash.Proof.cLeaf ℝ q8 q1491 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1567 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1359) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1491) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1359) (Cash.Proof.leaf
                            ⟨0, 1, 0⟩ q1491) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1563 q1566 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1568 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1359) rfl
                          have q1569 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1491) rfl
                          let q1570 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1491
                          have q1571 := Cash.Proof.mulL _ _ _ _ _ _ q1568 q1569 (@Cash.Proof.aj ℝ q8 q1360 q1570)
                          have q1572 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1571 (Cash.L.negD _ _ 4 q1567 (Cash.L.packD _ _ q1565))
                          have q1573 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q1360 q1570) Cash.Proof.Kind.eq q1572
                          have q1574 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q8 q1359) rfl
                          have q1575 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1491) rfl
                          let q1576 := Cash.Proof.leaf ⟨0, 512, 0⟩ q1359
                          have q1577 := @Cash.Proof.aj ℝ q8 q1576 (Cash.Proof.leaf ⟨256, 0, 0⟩ q1491)
                          have q1578 := Cash.Proof.heqMul _ _ _ q1573 (Cash.Proof.mulL _ _ _ _ _ _ q1574 q1575 q1577)
                          have q1579 := @Cash.Proof.aLeaf ℝ q8 q77 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1580 := @Cash.Proof.cLeaf ℝ q8 q77 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q1581 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q77) q712 (Cash.Proof.leaf ⟨2, 0, 0⟩ q77) Cash.Proof.z q712 q1580 (@Cash.Proof.azl ℝ q8 q712)
                          have q1582 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q71) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q250) q424 q1579 q1581
                          have q1583 := @Cash.Proof.cLeaf ℝ q8 q710 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1584 := Cash.Proof.both _ _ _ _ _ _ _ q1580 q1583 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1585 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q77) rfl
                          have q1586 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q710) rfl
                          let q1587 := Cash.Proof.leaf ⟨0, 1, 1⟩ q710
                          have q1588 := Cash.Proof.mulL _ _ _ _ _ _ q1585 q1586 (@Cash.Proof.aj ℝ q8 q78 q1587)
                          have q1589 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1588 (Cash.L.negD _ _ 4 q1584 (Cash.L.packD _ _ q1582))
                          have q1590 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q78 q1587) Cash.Proof.Kind.eq q1589
                          have q1591 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280000, 0⟩) (⟨0, 1280000, 0⟩) (@Cash.Proof.epsR ℝ q8 q77) rfl
                          have q1592 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1280000, 0⟩) (⟨640000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q710) rfl
                          let q1593 := Cash.Proof.leaf ⟨0, 1280000, 0⟩ q77
                          let q1594 := Cash.Proof.leaf ⟨640000, 0, 0⟩ q710
                          have q1595 := Cash.Proof.mulL _ _ _ _ _ _ q1591 q1592 (@Cash.Proof.aj ℝ q8 q1593 q1594)
                          let q1597 := Cash.Proof.node q373 (Cash.Proof.node q1312 (Cash.Proof.leaf ⟨0, 1, 0⟩ q626))
                          have q1598 := @Cash.Proof.cLeaf ℝ q8 q1311 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1599 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q626)
                          have q1600 := Cash.Proof.both _ _ _ _ _ _ _ q376 (Cash.Proof.left0 _ _ _ _ _ q1598 q1599) q1599
                          have q1601 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q258) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q271) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q256) q410
                            (@Cash.Proof.ajs ℝ q8 q1312 q373) q1600
                          have q1602 := @Cash.L.weaken ℝ _ q256 1 3 rfl (Cash.L.refute _ _ q412)
                          have q1603 := @Cash.Proof.cLeaf ℝ q8 q1311 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q1604 := @Cash.Proof.cLeaf ℝ q8 q626 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q1605 := @Cash.Proof.both ℝ _ q1312 (Cash.Proof.leaf ⟨0, 1, 0⟩ q626) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1311) (Cash.Proof.leaf ⟨1, 0, 0⟩ q626) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1603 q1604
                            (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1606 := Cash.Proof.both _ _ _ _ _ _ _ q1380 q1605 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1608 := fun (q1596 : Cash.L.D q1597 3) => Cash.L.orClash _ _ _ _ q1601 q1602 (Cash.L.negD _ _ _ q1606 q1596)
                          have q1609 := @Cash.L.unpackD ℝ q8 q1597 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1608)
                          have q1610 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q8 q372) rfl
                          have q1611 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q8 q1311) rfl
                          have q1612 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q626) rfl
                          let q1613 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ q1311
                          let q1614 := Cash.Proof.leaf ⟨10240000, 0, 0⟩ q626
                          have q1615 := Cash.Proof.mulL _ _ _ _ _ _ q1611 q1612 (@Cash.Proof.aj ℝ q8 q1613 q1614)
                          have q1616 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 10240000, 0⟩ q372) (Cash.Proof.node q1613 q1614)
                          have q1617 := Cash.Proof.heqMul _ _ _ q1609 (Cash.Proof.mulL _ _ _ _ _ _ q1610 q1615 q1616)
                          have q1618 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1590 q1595) q1617 (@Cash.Proof.both ℝ _ q1593 q1594 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q1593 _) (@Cash.Proof.right1 ℝ _ q1613 q1614 q1594 _ _
                            (@Cash.Proof.aj ℝ _ q1594 q1614) (@Cash.Proof.aj ℝ _ q1613 _)) (@Cash.Proof.aj ℝ _ _ _))
                          have q1619 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1578 q1618 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q1576 _ q1613 _ _ _ _ (@Cash.Proof.ajs ℝ _ q1576 q1613) (@Cash.Proof.aj ℝ _ _ _)
                            (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                          have q1620 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1561 q1619 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q1593 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ q1593)
                            (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.both ℝ _ q1556 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q1556 _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                          have q1621 := @Cash.Proof.aLeaf ℝ q8 q372 (⟨0, 20480000, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 30720000, 0⟩) rfl
                          let q1622 := Cash.Proof.leaf ⟨0, 30720000, 0⟩ q372
                          have q1623 := Cash.Proof.left0 _ _ _ _ _ q1621 (@Cash.Proof.aj ℝ q8 q1622 q1487)
                          let q1624 := Cash.Proof.node q1622 q1487
                          have q1625 := Cash.Proof.left0 _ _ _ _ _ q1623 (@Cash.Proof.aj ℝ q8 q1624 q1519)
                          let q1626 := Cash.Proof.leaf ⟨0, 81920000, 0⟩ q821
                          let q1627 := Cash.Proof.node q1624 q1519
                          have q1628 := Cash.Proof.right1 _ _ _ _ _ q1625 (@Cash.Proof.aj ℝ q8 q1626 q1627)
                          have q1629 := @Cash.Proof.aLeaf ℝ q8 q172 (⟨0, 1024, 0⟩) (⟨0, 64, 0⟩) (⟨0, 1088, 0⟩) rfl
                          let q1630 := Cash.Proof.leaf ⟨0, 1088, 0⟩ q172
                          have q1631 := Cash.Proof.left1 _ _ _ _ _ q1629 (@Cash.Proof.aj ℝ q8 q1449 q1630)
                          let q1632 := Cash.Proof.node q1449 q1630
                          have q1633 := Cash.Proof.right1 _ _ _ _ _ q1631 (@Cash.Proof.aj ℝ q8 q1593 q1632)
                          have q1634 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1593 q1632) (Cash.Proof.node q1626 q1627)
                          have q1635 := @Cash.Proof.cLeaf ℝ q8 q1491 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                          let q1636 := Cash.Proof.node q1594 q1614
                          have q1637 := Cash.Proof.right0 _ _ _ _ _ q1635 (@Cash.Proof.azl ℝ q8 q1636)
                          let q1638 := Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ q1371) q1557
                          have q1639 := Cash.Proof.right1 _ _ _ _ _ q1637 (@Cash.Proof.aj ℝ q8 q1638 q1636)
                          let q1640 := Cash.Proof.node (Cash.Proof.node q1452 q1485) (Cash.Proof.node q1498 q1521)
                          let q1641 := Cash.Proof.node q1638 q1636
                          have q1642 := Cash.Proof.left1 _ _ _ _ _ q1639 (@Cash.Proof.aj ℝ q8 q1640 q1641)
                          have q1643 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1556 (Cash.Proof.node q1613 q1576)) (Cash.Proof.node q1640 q1641)
                          have q1644 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1633 q1628 q1634) (Cash.Proof.right1 _ _ _ _ _ q1642 q1643) (@Cash.Proof.aj ℝ _ _ _)
                          have q1645 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1525 q1620 q1644
                          let q1646 := Cash.Proof.node q1593 q1336
                          have q1647 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1336 q1593) (@Cash.Proof.aj ℝ q8 q1646 q1352)
                          have q1648 := @Cash.Proof.aLeaf ℝ q8 q172 (⟨0, 2048, 0⟩) (⟨0, 1088, 0⟩) (⟨0, 3136, 0⟩) rfl
                          let q1649 := Cash.Proof.leaf ⟨0, 3136, 0⟩ q172
                          have q1650 := Cash.Proof.left1 _ _ _ _ _ q1648 (@Cash.Proof.aj ℝ q8 q1268 q1649)
                          let q1651 := Cash.Proof.node q1268 q1649
                          have q1652 := Cash.Proof.right1 _ _ _ _ _ q1650 (@Cash.Proof.aj ℝ q8 q1449 q1651)
                          have q1653 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1646 q1352) (Cash.Proof.node q1449 q1651)
                          have q1654 := @Cash.Proof.aLeaf ℝ q8 q372 (⟨0, 40960000, 0⟩) (⟨0, 30720000, 0⟩) (⟨0, 71680000, 0⟩) rfl
                          let q1655 := Cash.Proof.leaf ⟨0, 71680000, 0⟩ q372
                          have q1656 := Cash.Proof.right0 _ _ _ _ _ q1654 (@Cash.Proof.aj ℝ q8 q1655 q1487)
                          let q1657 := Cash.Proof.node q1655 q1487
                          have q1658 := Cash.Proof.right0 _ _ _ _ _ q1656 (@Cash.Proof.aj ℝ q8 q1657 q1519)
                          have q1659 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1626 q1271) (Cash.Proof.node q1657 q1519)
                          have q1660 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1271 q1626) q1658 q1659
                          have q1661 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1647 q1652 q1653) q1660 (@Cash.Proof.aj ℝ _ _ _)
                          have q1662 := @Cash.Proof.cLeaf ℝ q8 q1311 (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) rfl
                          have q1663 := @Cash.Proof.left1 ℝ _ q1398 q1317 q1613 Cash.Proof.z q1398 q1662 (@Cash.Proof.azr ℝ q8 q1398)
                          have q1664 := @Cash.Proof.cLeaf ℝ q8 q1359 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                          have q1665 := @Cash.Proof.left1 ℝ _ q1400 q1365 q1576 Cash.Proof.z q1400 q1664 (@Cash.Proof.azr ℝ q8 q1400)
                          let q1666 := Cash.Proof.node q1400 q1391
                          have q1667 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node q1400 q1365) q1391 q1576 q1400 q1666 q1665 (@Cash.Proof.aj ℝ q8 q1400 q1391)
                          have q1668 := Cash.Proof.both _ _ _ _ _ _ _ q1663 q1667 (@Cash.Proof.aj ℝ q8 q1398 q1666)
                          have q1669 := @Cash.Proof.cLeaf ℝ q8 q1216 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                          have q1670 := @Cash.Proof.left1 ℝ _ q1273 q1222 q1556 Cash.Proof.z q1273 q1669 (@Cash.Proof.azr ℝ q8 q1273)
                          have q1671 := @Cash.Proof.left0 ℝ _ q1416 q1264 q1556 q1273 (Cash.Proof.node q1273 q1264) q1670 (@Cash.Proof.aj ℝ q8 q1273 q1264)
                          have q1672 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1273 q1264) (Cash.Proof.node q1398 q1666)
                          have q1673 := @Cash.Proof.cLeaf ℝ q8 q1371 (⟨0, 40960000, 0⟩) (⟨40960000, 0, 0⟩) rfl
                          have q1674 := @Cash.Proof.cLeaf ℝ q8 q1279 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
                          have q1675 := @Cash.Proof.both ℝ _ q1392 q1287 (Cash.Proof.leaf ⟨40960000, 0, 0⟩ q1371) q1557 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1673 q1674 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1676 := Cash.Proof.right0 _ _ _ _ _ q1675 (@Cash.Proof.azl ℝ q8 q1636)
                          have q1677 := @Cash.Proof.cLeaf ℝ q8 q1308 (⟨0, 20480000, 0⟩) (⟨20480000, 0, 0⟩) rfl
                          have q1678 := @Cash.Proof.right0 ℝ _ q1452 q1485 q1318 Cash.Proof.z q1485 q1677 (@Cash.Proof.azl ℝ q8 q1485)
                          have q1679 := @Cash.Proof.cLeaf ℝ q8 q1213 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                          have q1680 := @Cash.Proof.cLeaf ℝ q8 q1356 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                          have q1681 := @Cash.Proof.both ℝ _ q1223 q1366 q1498 q1521 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1679 q1680 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1682 := @Cash.Proof.both ℝ _ q1318 q1420 (Cash.Proof.node q1452 q1485) (Cash.Proof.node q1498 q1521) q1485 Cash.Proof.z q1485 q1678 q1681 (@Cash.Proof.azr ℝ q8 q1485)
                          have q1683 := Cash.Proof.both _ _ _ _ _ _ _ q1682 q1676 (@Cash.Proof.aj ℝ q8 q1485 q1636)
                          have q1684 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1671 q1668 q1672) q1683 (@Cash.Proof.aj ℝ _ _ _)
                          have q1685 := Cash.Proof.both _ _ _ _ _ _ _ q1661 q1684 (@Cash.Proof.aj ℝ _ _ _)
                          have q1686 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1431 q1645 q1685
                          have q1687 := @Cash.Proof.cLeaf ℝ q8 q139 (⟨20480000, 0, 0⟩) (⟨0, 20480000, 0⟩) rfl
                          have q1688 := @Cash.Proof.cLeaf ℝ q8 q190 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
                          have q1689 := @Cash.Proof.cLeaf ℝ q8 q204 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                          have q1690 := @Cash.Proof.both ℝ _ q196 q565 q1261 q1267 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1688 q1689 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1691 := @Cash.Proof.cLeaf ℝ q8 q172 (⟨3136, 0, 0⟩) (⟨0, 3136, 0⟩) rfl
                          have q1692 := @Cash.Proof.both ℝ _ q776 q754 q1268 q1649 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1690 q1691 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1693 := @Cash.Proof.both ℝ _ q145 q1153 q1449 q1651 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1687 q1692 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1694 := @Cash.Proof.cLeaf ℝ q8 q77 (⟨1280000, 0, 0⟩) (⟨0, 1280000, 0⟩) rfl
                          have q1695 := @Cash.Proof.cLeaf ℝ q8 q96 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                          have q1696 := @Cash.Proof.both ℝ _ q83 q102 q1593 q1336 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1694 q1695 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1697 := @Cash.Proof.cLeaf ℝ q8 q114 (⟨8192, 0, 0⟩) (⟨0, 8192, 0⟩) rfl
                          have q1698 := @Cash.Proof.both ℝ _ (Cash.Proof.node q83 q102) q120 q1646 q1352 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1696 q1697 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1699 := Cash.Proof.both _ _ _ _ _ _ _ q1698 q1693 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1700 := @Cash.Proof.cLeaf ℝ q8 q821 (⟨81920000, 0, 0⟩) (⟨0, 81920000, 0⟩) rfl
                          have q1701 := @Cash.Proof.cLeaf ℝ q8 q872 (⟨3200000000, 0, 0⟩) (⟨0, 3200000000, 0⟩) rfl
                          have q1702 := Cash.Proof.both _ _ _ _ _ _ _ q1700 q1701 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1703 := @Cash.Proof.cLeaf ℝ q8 q372 (⟨71680000, 0, 0⟩) (⟨0, 71680000, 0⟩) rfl
                          have q1704 := Cash.Proof.both _ _ _ _ _ _ _ q1703 q1456 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1705 := @Cash.Proof.cLeaf ℝ q8 q1087 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                          have q1706 := @Cash.Proof.left1 ℝ _ q1047 q1093 q1519 Cash.Proof.z q1047 q1705 (@Cash.Proof.azr ℝ q8 q1047)
                          have q1707 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1174 q997) (Cash.Proof.node q1047 q1093) q1657 q1519 Cash.Proof.z q1047 q1047 q1704 q1706 (@Cash.Proof.azl ℝ q8 q1047)
                          have q1708 := Cash.Proof.both _ _ _ _ _ _ _ q1702 q1707 (@Cash.Proof.azl ℝ q8 q1047)
                          have q1709 := Cash.Proof.both _ _ _ _ _ _ _ q1699 q1708 (@Cash.Proof.azl ℝ q8 q1047)
                          have q1710 := @Cash.Proof.cLeaf ℝ q8 q799 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                          have q1711 := @Cash.Proof.cLeaf ℝ q8 q1084 (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) rfl
                          have q1712 := @Cash.Proof.both ℝ _ q817 q1094 q1273 q1264 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1710 q1711 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1713 := @Cash.Proof.cLeaf ℝ q8 q93 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                          have q1714 := @Cash.Proof.cLeaf ℝ q8 q851 (⟨0, 800000000, 0⟩) (⟨800000000, 0, 0⟩) rfl
                          have q1715 := @Cash.Proof.both ℝ _ q103 q859 q1286 q1305 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1713 q1714 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1716 := @Cash.Proof.cLeaf ℝ q8 q942 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                          have q1717 := @Cash.Proof.cLeaf ℝ q8 q640 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
                          have q1718 := @Cash.Proof.both ℝ _ q950 q664 q1337 q1353 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1716 q1717 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1719 := @Cash.Proof.cLeaf ℝ q8 q136 (⟨0, 40960000, 0⟩) (⟨40960000, 0, 0⟩) rfl
                          have q1720 := @Cash.Proof.both ℝ _ q1179 q146 q1400 q1391 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1718 q1719 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1721 := @Cash.Proof.both ℝ _ q1181 q1182 q1398 q1666 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1715 q1720 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1722 := @Cash.Proof.both ℝ _ q1141 q1184 (Cash.Proof.node q1273 q1264) (Cash.Proof.node q1398 q1666) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1712 q1721 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1723 := @Cash.Proof.right1 ℝ _ q1457 q1037 q1049 Cash.Proof.z q1457 q1474 (@Cash.Proof.azr ℝ q8 q1457)
                          have q1724 := @Cash.Proof.cLeaf ℝ q8 q710 (⟨0, 640000, 0⟩) (⟨640000, 0, 0⟩) rfl
                          have q1725 := @Cash.Proof.cLeaf ℝ q8 q626 (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
                          have q1726 := @Cash.Proof.both ℝ _ q726 q636 q1594 q1614 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1724 q1725 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                          have q1727 := @Cash.Proof.both ℝ _ q1049 q742 q1485 q1636 q1457 Cash.Proof.z q1457 q1723 q1726 (@Cash.Proof.azr ℝ q8 q1457)
                          have q1728 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1141 q1184) (Cash.Proof.node q1049 q742) (Cash.Proof.node (Cash.Proof.node q1273 q1264) (Cash.Proof.node q1398 q1666))
                            (Cash.Proof.node q1485 q1636) Cash.Proof.z q1457 q1457 q1722 q1727 (@Cash.Proof.azl ℝ q8 q1457)
                          have q1729 := Cash.Proof.both _ _ _ _ _ _ _ q1709 q1728 (@Cash.Proof.aj ℝ q8 q1047 q1457)
                          have q1732 := fun (q1 : ¬2 * q5 ≤ q6) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q30 q32 q33) (@Cash.Proof.negLE ℝ _ _ q6 q1) :); have q38 := (Cash.L.posScaleD _ _ _ 1
                            (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q35 q36 q37) (Cash.L.packD _ _ q34) :); have q41 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q40 q38 :);
                            have q47 := (fun (q24 : Cash.L.D q25 6) => have q27 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q26 q24 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
                            (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q16) q43 q45 _ 5 _ _ q27 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q23)) q41 (@Cash.L.topD ℝ q8 q18)
                            (@Eq.refl Bool true) :) :); have q49 := (fun (q19 : Cash.L.D q16 6) => Cash.L.Product.conflict _ _ _ q21 _ 5 _ q19 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q23)) (Cash.L.refute _ _ q47) rfl :); have q52 := (fun
                            (q7 : Cash.L.D q18 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q16) q43 q45 _ _ _ _ q50 (Cash.L.refute _ _ q49) q41 q7
                            (@Eq.refl Bool true) :); have q53 := (@Cash.L.unpackD ℝ q8 q18 Cash.Proof.Kind.gt (Cash.L.refute _ _ q52) :); have q1039 := (@Cash.L.weaken ℝ _ q25 1 3 rfl (Cash.L.refute _ _ q47) :);
                            have q1040 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q26 q1039 :); have q1042 := (fun (q1035 : Cash.L.D q1038 3) => Cash.L.orClash _ _ _ _
                            (@Cash.L.prodLinked ℝ _ _ _ q25 q12 _ _ q14 _ q1038 q55 (@Cash.L.linkAtom ℝ _ _ q25) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12) q29 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.both ℝ _ _ q1037 _ _ q14 _ q14
                            (@Cash.Proof.left1 ℝ _ q14 _ _ _ q14 q56 (@Cash.Proof.azr ℝ q8 q14)) (@Cash.Proof.cLeaf ℝ _ q1036 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q8 q14))) q1040 q1035 :);
                            have q1043 := (@Cash.L.unpackD ℝ q8 q1038 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1042) :); have q1058 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1029 q1034) (Cash.Proof.heqMul _ _ _ q1043 q1051)
                            (Cash.Proof.right0 _ _ _ _ _ q1056 q1057) :); have q1083 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1058 (Cash.Proof.hmul _ _ _ _ _ q1071 q65 q1074) q1082 :);
                            have q1104 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q1083 q1096 q1103 :); have q1119 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1017 q1104 q1118 :);
                            have q1146 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q967 q1119 (Cash.Proof.both _ _ _ _ _ _ _ q1140 q1144 q1145) :);
                            have q1189 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q798 q1146 q1188 :); have q1730 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1189 q1686 q1729 :);
                            have q1731 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q53 q1730 (@Cash.Proof.both ℝ _ q14 _ q1047 q1457 _ _ _ (@Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) q44 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) :);
                            (Cash.Proof.hfalse q1731 :)
                          exact Classical.byContradiction q1732)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                       let q3 := t.toDial
                                                                       let q4 : ℝ := Nat.cast q3.N
                                                                       let q5 : ℝ := Nat.cast q3.I.G
                                                                       let q6 := q5 ^ 100
                                                                       let q8 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                       let q9 := q4⁻¹
                                                                       let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                                                       let q11 := Cash.Proof.pre (Shape.vol a) 1 q10
                                                                       let q12 := Cash.Proof.leaf ⟨2, 0, 0⟩ q11
                                                                       let q13 := Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps
                                                                       let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                                                       let q15 := q6⁻¹
                                                                       let q16 := Cash.Proof.pre q15 1 Cash.Proof.eps
                                                                       let q17 := Cash.Proof.pre (Shape.vol a) 1 q16
                                                                       let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
                                                                       let q19 := Cash.Proof.pre (Cash.L.Lg q18) 1 Cash.Proof.eps
                                                                       let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                                                                       let q21 := Cash.Proof.node q14 q20
                                                                       have q23 := Cash.Proof.preL (Shape.vol a) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q16)
                                                                       have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                                                       let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Shape.vol a) 1 Cash.Proof.eps)
                                                                       have q27 := Cash.Proof.preL (Shape.vol a) _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q10)
                                                                       have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                                                       let q35 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                                       have q36 := @Cash.Proof.cLeaf ℝ q8 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q36
                                                                       have q38 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                                                                       have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q37 q38
                                                                       have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                         (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q8 q3.N)
                                                                       have q43 := fun (q34 : q4 < 0) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 q34 :); have q42 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q40)
                                                                         (Cash.L.negD _ _ 5 q36 (Cash.L.packD _ _ q41)) :); (Cash.L.botD _ q42 :)
                                                                       have q45 := fun (q29 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) 2) => have q33 := (fun (q30 : 0 ≤ q9) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
                                                                         (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                                                         (@Cash.Proof.azr ℝ _ _)) q30 :); have q32 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q31) q29 :); (Cash.L.botD _ q32 :) :);
                                                                         (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q8 q4)) q33 q43 :)
                                                                       let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                                       have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) rfl
                                                                       have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Shape.vol a)) q51 (@Cash.Proof.azr ℝ q8 q26)
                                                                       have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (@Shape.vol_nonneg (Stage.g t.toStage r) a)
                                                                       let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
                                                                       have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q15) q57 (@Cash.Proof.azr ℝ q8 q55)
                                                                       have q63 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q8 q5)
                                                                       have q64 := Cash.Proof.preB q5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                                                       have q66 := Cash.Proof.preB q5 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                                                       have q68 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q63 q65) (@Cash.Proof.normAtom ℝ q8 q5) q67
                                                                       have q69 := Cash.Proof.preB q5 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                                                       have q71 := Cash.Proof.preB q5 _ _ _ 6 6 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 rfl
                                                                       have q73 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q68 q70) q72
                                                                       have q74 := Cash.Proof.preB q5 _ _ _ 12 12 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                                                                       have q76 := Cash.Proof.preB q5 _ _ _ 24 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
                                                                       have q78 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q73 q75) (@Cash.Proof.normAtom ℝ q8 q5) q77
                                                                       have q79 := Cash.Proof.preB q5 _ _ _ 25 25 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
                                                                       have q81 := Cash.Proof.preB q5 _ _ _ 50 50 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
                                                                       have q83 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q78 q80) q82
                                                                       let q84 := Cash.Proof.pre q5 100 Cash.Proof.eps
                                                                       have q85 := @Cash.Proof.cLeaf ℝ q8 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (Cash.Proof.normNeg _ _ _ q83 q85) (@Cash.Proof.azl ℝ _ _)
                                                                       have q89 := fun (q62 : q6 < 0) => have q87 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q86 q62 :); have q88 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q87)
                                                                         (@Cash.L.negD ℝ _ _ _ 5 q85 (@Cash.L.packD ℝ _ _ _ (@Cash.Proof.hsq ℝ _ _ _ q82))) :); (Cash.L.botD _ q88 :)
                                                                       have q91 := fun (q54 : Cash.L.D q55 2) => have q61 := (fun (q56 : 0 ≤ q15) => have q59 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q58 q56 :);
                                                                         have q60 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q59) q54 :); (Cash.L.botD _ q60 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q8 q6)) q61 q89 :)
                                                                       have q93 := fun (q50 : Cash.L.D q18 2) => Cash.L.Product.conflict _ _ _ q24 5 _ _ (Cash.L.packD _ _ q53) (Cash.L.refute _ _ q91) q50 rfl
                                                                       have q94 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q11) rfl
                                                                       have q95 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q8 2) (@Eq.trans ℝ _ _ q47 (@Cash.Rules.div_rule ℝ _ _ q4) (@Cash.Proof.normMul ℝ _ _ q9 q26 _ q47
                                                                         (@Cash.Proof.normAtom ℝ q8 (Shape.vol a)) (@Cash.Proof.normAtom ℝ _ q9) q28)) q94
                                                                       have q96 := @Cash.Proof.cLeaf ℝ q8 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q97 := @Cash.Proof.normMul ℝ _ (Shape.vol a) q15 q26 q55 q18 (@Cash.Proof.normAtom ℝ q8 (Shape.vol a)) (@Cash.Proof.normAtom ℝ q8 q15) q24
                                                                       have q98 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (Shape.vol a) q6) q97
                                                                       have q99 := @Cash.Proof.aj ℝ q8 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                                                       have q100 := Cash.Proof.normSub _ _ _ _ _ q95 (Cash.Proof.normNeg _ _ _ q98 q96) q99
                                                                       have q102 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q11) rfl
                                                                       have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q17) (@Eq.refl Bool true)
                                                                       have q104 := @Cash.Proof.aj ℝ q8 q47 (Cash.Proof.leaf ⟨0, 1, 1⟩ q17)
                                                                       have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q17) rfl
                                                                       have q107 := @Cash.Proof.mulL ℝ _ q47 (Cash.Proof.leaf ⟨0, 1, 1⟩ q17) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) (Cash.Proof.node q12
                                                                         (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)) q48 q106 q99
                                                                       have q109 := @Cash.Proof.cLeaf ℝ q8 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q110 := @Cash.Proof.left1 ℝ _ q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17) q18 Cash.Proof.z q12 q109 (@Cash.Proof.azr ℝ q8 q12)
                                                                       have q111 := @Cash.Proof.cLeaf ℝ q8 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                                                                       have q113 := @Cash.Proof.left1 ℝ _ q14 q20 q112 Cash.Proof.z q14 q111 (@Cash.Proof.azr ℝ q8 q14)
                                                                       have q119 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q6))
                                                                       let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 50 Cash.Proof.eps)
                                                                       let q129 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 25 Cash.Proof.eps)
                                                                       let q131 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 24 Cash.Proof.eps)
                                                                       let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 12 Cash.Proof.eps)
                                                                       let q135 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 6 Cash.Proof.eps)
                                                                       let q137 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 3 Cash.Proof.eps)
                                                                       let q139 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 2 Cash.Proof.eps)
                                                                       let q141 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                                       let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ q141
                                                                       let q144 := q3.I.L
                                                                       let q145 := Cash.Proof.pre q144 32 Cash.Proof.eps
                                                                       let q146 := Cash.Proof.leaf ⟨1, 0, 0⟩ q145
                                                                       let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q144 16 Cash.Proof.eps)
                                                                       let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q144 8 Cash.Proof.eps)
                                                                       let q152 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q144 4 Cash.Proof.eps)
                                                                       let q154 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q144 2 Cash.Proof.eps)
                                                                       let q156 := Cash.Proof.pre q144 1 Cash.Proof.eps
                                                                       let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q156
                                                                       have q158 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                       have q159 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                       have q160 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                       have q161 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                       have q162 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                       have q163 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                       have q164 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q165 := Cash.L.assemble _ _ _ _ _ _ q160 q160 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q163 q164
                                                                       have q166 := Cash.L.assemble _ _ _ _ _ _ q165 q160 (@Cash.Proof.hpos ℝ q8 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q161 q162
                                                                       have q167 := Cash.L.assemble _ _ _ _ _ _ q166 q166 (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨8, 0, 0⟩) rfl) q158 q159
                                                                       have q168 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                                       have q169 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                       have q170 := Cash.L.assemble _ _ _ _ _ _ q167 q168 (@Cash.Proof.hpos ℝ q8 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨15625, 0, 0⟩) rfl) q169 (@Cash.Proof.ajs ℝ _ _ _)
                                                                       have q171 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                       have q172 := Cash.Proof.left0 _ _ _ _ _ q171 (@Cash.Proof.azl ℝ q8 q157)
                                                                       have q173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                       have q174 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl)
                                                                       have q175 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1000000, 0, 0⟩) rfl) q173 q174
                                                                       have q176 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                                       have q177 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 1000000) q176
                                                                       have q178 := @Cash.Proof.ajs ℝ q8 q157 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                                       have q179 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q144) q177 q178
                                                                       have q180 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q179 (And.left (Dial.pay q3))
                                                                       have q181 := @Cash.Proof.cLeaf ℝ q8 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q182 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q157 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                         ⟨0, 1, 0⟩ q156) Cash.Proof.z Cash.Proof.z Cash.Proof.z q171 q181 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q183 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                       have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q8 q156) (@Eq.refl Bool true)
                                                                       have q185 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q156)
                                                                       have q186 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q183 q184 q185) (Cash.L.negD _ _ 5 q182
                                                                         (Cash.L.packD _ _ q180))
                                                                       have q187 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q188 := @Cash.Proof.cLeaf ℝ q8 q156 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                       have q189 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q156) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                         (Cash.Proof.leaf ⟨1, 0, 999999⟩ q156) Cash.Proof.z Cash.Proof.z Cash.Proof.z q187 q188 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q190 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                       have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q156) rfl
                                                                       have q192 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q157
                                                                       have q193 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q156) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps)
                                                                         (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q157 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q157) q190 q191 q192
                                                                       have q194 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q8 (⟨1000000, 0, 0⟩) rfl) q193 (Cash.L.negD _ _ _ q189 q186)
                                                                       have q195 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                       have q196 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q197 := Cash.Proof.pre (Cash.L.Lg q157) 1 Cash.Proof.eps
                                                                       let q198 := Cash.Proof.leaf ⟨1, 0, 0⟩ q197
                                                                       have q199 := Cash.Proof.left1 _ _ _ _ _ q196 (@Cash.Proof.azr ℝ q8 q198)
                                                                       have q200 := Cash.Proof.both _ _ _ _ _ _ _ q199 q195 (@Cash.Proof.azr ℝ q8 q198)
                                                                       let q201 := Cash.Proof.node (Cash.Proof.node q198 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q203 := fun (q155 : Cash.L.D q157 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q157) q170 q172 q200 _ _ _ _ q155 q175 q194
                                                                         (@Cash.L.topD ℝ q8 q201) (@Eq.refl Bool true)
                                                                       have q204 := Cash.Proof.preB q144 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q204 rfl
                                                                       have q207 := fun (q153 : Cash.L.D q154 6) => Cash.L.Product.conflict _ _ _ q205 _ _ _ (Cash.L.refute _ _ q203) (Cash.L.refute _ _ q203) q153 (@Eq.refl Bool true)
                                                                       have q208 := Cash.Proof.preB q144 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q208 rfl
                                                                       have q211 := fun (q151 : Cash.L.D q152 6) => Cash.L.Product.conflict _ _ _ q209 _ _ _ (Cash.L.refute _ _ q207) (Cash.L.refute _ _ q207) q151 (@Eq.refl Bool true)
                                                                       have q212 := Cash.Proof.preB q144 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q213 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q212 rfl
                                                                       have q215 := fun (q149 : Cash.L.D q150 6) => Cash.L.Product.conflict _ _ _ q213 _ _ _ (Cash.L.refute _ _ q211) (Cash.L.refute _ _ q211) q149 (@Eq.refl Bool true)
                                                                       have q216 := Cash.Proof.preB q144 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q217 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q216 rfl
                                                                       have q219 := fun (q147 : Cash.L.D q148 6) => Cash.L.Product.conflict _ _ _ q217 _ _ _ (Cash.L.refute _ _ q215) (Cash.L.refute _ _ q215) q147 (@Eq.refl Bool true)
                                                                       have q220 := Cash.Proof.preB q144 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q220 rfl
                                                                       have q223 := fun (q143 : Cash.L.D q146 6) => Cash.L.Product.conflict _ _ _ q221 _ _ _ (Cash.L.refute _ _ q219) (Cash.L.refute _ _ q219) q143 (@Eq.refl Bool true)
                                                                       have q224 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q8 q144)
                                                                       have q225 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q224 q205) q209
                                                                       have q226 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q225 q213) q217
                                                                       have q227 := @Cash.Proof.cLeaf ℝ q8 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q228 := @Cash.Proof.normNeg ℝ _ (q144 ^ 32 :) q146 (Cash.Proof.leaf ⟨0, 1, 0⟩ q145) (Cash.Proof.powDouble _ _ _ _ q226 q221) q227
                                                                       have q229 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q228 (@Cash.Proof.ajs ℝ _ q142 _)
                                                                       have q230 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q229 (And.left (And.right (Dial.pay q3)))
                                                                       have q231 := @Cash.Proof.cLeaf ℝ q8 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q232 := @Cash.Proof.cLeaf ℝ q8 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q233 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q145) q142 q146 (Cash.Proof.leaf ⟨0, 1, 0⟩ q141) Cash.Proof.z Cash.Proof.z Cash.Proof.z q231 q232
                                                                         (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q234 := @Cash.Proof.cLeaf ℝ q8 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q235 := @Cash.Proof.left1 ℝ _ q146 (Cash.Proof.leaf ⟨0, 1, 0⟩ q141) q142 Cash.Proof.z q146 q234 (@Cash.Proof.azr ℝ q8 q146)
                                                                       let q236 := Cash.Proof.pre (Cash.L.Lg q142) 1 Cash.Proof.eps
                                                                       have q237 := @Cash.Proof.cLeaf ℝ q8 q236 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q238 := Cash.Proof.pre (Cash.L.Lg q146) 1 Cash.Proof.eps
                                                                       let q239 := Cash.Proof.leaf ⟨1, 0, 0⟩ q238
                                                                       have q240 := Cash.Proof.left0 _ _ _ _ _ q237 (@Cash.Proof.azl ℝ q8 q239)
                                                                       have q241 := @Cash.Proof.cLeaf ℝ q8 q236 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q242 := @Cash.Proof.cLeaf ℝ q8 q238 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q243 := Cash.Proof.leaf ⟨1, 0, 0⟩ q236
                                                                       let q244 := Cash.Proof.leaf ⟨0, 1, 0⟩ q236
                                                                       have q245 := @Cash.Proof.both ℝ _ q243 (Cash.Proof.leaf ⟨0, 1, 0⟩ q238) q244 q239 Cash.Proof.z Cash.Proof.z Cash.Proof.z q241 q242 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       let q246 := Cash.Proof.node q243 (Cash.Proof.leaf ⟨0, 1, 0⟩ q238)
                                                                       have q248 := fun (q140 : Cash.L.D q142 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q146)
                                                                         (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q142) q235 q240 _ _ 6 7 (Cash.L.refute _ _ q223) q140 (Cash.L.negD _ _ 5 q233 (Cash.L.packD _ _ q230))
                                                                         (Cash.L.negD _ _ _ q245 (@Cash.L.topD ℝ q8 q246)) (@Eq.refl Bool true)
                                                                       have q250 := fun (q138 : Cash.L.D q139 6) => Cash.L.Product.conflict _ _ _ q65 _ _ _ (Cash.L.refute _ _ q248) (Cash.L.refute _ _ q248) q138 rfl
                                                                       have q252 := fun (q136 : Cash.L.D q137 6) => Cash.L.Product.conflict _ _ _ q67 _ _ _ (Cash.L.refute _ _ q250) (Cash.L.refute _ _ q248) q136 rfl
                                                                       have q254 := fun (q134 : Cash.L.D q135 6) => Cash.L.Product.conflict _ _ _ q70 _ _ _ (Cash.L.refute _ _ q252) (Cash.L.refute _ _ q252) q134 rfl
                                                                       have q256 := fun (q132 : Cash.L.D q133 6) => Cash.L.Product.conflict _ _ _ q72 _ _ _ (Cash.L.refute _ _ q254) (Cash.L.refute _ _ q254) q132 rfl
                                                                       have q258 := fun (q130 : Cash.L.D q131 6) => Cash.L.Product.conflict _ _ _ q75 _ _ _ (Cash.L.refute _ _ q256) (Cash.L.refute _ _ q256) q130 rfl
                                                                       have q260 := fun (q128 : Cash.L.D q129 6) => Cash.L.Product.conflict _ _ _ q77 _ _ _ (Cash.L.refute _ _ q258) (Cash.L.refute _ _ q248) q128 rfl
                                                                       have q262 := fun (q126 : Cash.L.D q127 6) => Cash.L.Product.conflict _ _ _ q80 _ _ _ (Cash.L.refute _ _ q260) (Cash.L.refute _ _ q260) q126 rfl
                                                                       have q264 := fun (q125 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) 6) => Cash.L.Product.conflict _ _ _ q82 _ _ _ (Cash.L.refute _ _ q262)
                                                                         (Cash.L.refute _ _ q262) q125 rfl
                                                                       have q267 := fun (q124 : q6 ≤ 0) => have q265 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q86 q124 :); have q266 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q265)
                                                                         (Cash.L.negD _ _ _ q85 (Cash.L.refute _ _ q264)) :); (Cash.L.botD _ q266 :)
                                                                       have q268 := fun (q118 : Cash.L.D q55 6) => have q123 := (fun (q120 : 0 < q15) => have q121 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q58 q120 :);
                                                                         have q122 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q121) q118 :); (Cash.L.botD _ q122 :) :); (Or.elim (And.left q119) q123 q267 :)
                                                                       have q271 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q48 (@Cash.L.topD ℝ q8 q47)
                                                                       have q275 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
                                                                       have q276 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q277 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                       have q278 := Cash.L.log2Upper _ _ q160 (Cash.Proof.left1 _ _ _ _ _ q276 q277)
                                                                       have q279 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                       have q280 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                       have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q280 rfl
                                                                       have q282 := Cash.Proof.mulL _ _ _ _ _ _ q279 q281 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q283 := Cash.L.posScaleD _ _ _ 1 q275 q282 (Cash.L.packD _ _ q278)
                                                                       have q284 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                         (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q283
                                                                       have q285 := @Cash.Proof.hpos ℝ q8 (⟨270866931852365005898630703, 0, 892849999999⟩) rfl
                                                                       have q286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨270866931852365005898630703, 0, 892849999999⟩) (⟨270866931852365005898630703, 0, 892849999999⟩)
                                                                         (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                       have q287 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨270866931852365005898630703, 0, 892849999999⟩) (⟨0, 7815567480043163874, 17856⟩) q280 rfl
                                                                       have q288 := Cash.Proof.mulL _ _ _ _ _ _ q286 q287 (@Cash.Proof.aj ℝ _ _ _)
                                                                       let q289 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 78 Cash.Proof.eps)
                                                                       let q290 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 156 Cash.Proof.eps)
                                                                       have q291 := Cash.Proof.preB q5 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q292 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q291 rfl
                                                                       let q293 := Cash.Proof.pre (Cash.L.Lg q289) 1 Cash.Proof.eps
                                                                       have q294 := @Cash.Proof.aLeaf ℝ q8 q293 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q295 := @Cash.Proof.cLeaf ℝ q8 q293 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       let q296 := Cash.Proof.pre (Cash.L.Lg q290) 1 Cash.Proof.eps
                                                                       let q297 := Cash.Proof.leaf ⟨1, 0, 0⟩ q296
                                                                       have q298 := Cash.Proof.left1 _ _ _ _ _ q295 (@Cash.Proof.azr ℝ q8 q297)
                                                                       have q299 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q289) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q290) q292 q294 q298
                                                                       have q300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q296) (@Eq.refl Bool true)
                                                                       have q301 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q8 q293) (@Eq.refl Bool true)
                                                                       let q302 := Cash.Proof.leaf ⟨64, 0, 0⟩ q296
                                                                       have q303 := @Cash.Proof.aj ℝ q8 q302 (Cash.Proof.leaf ⟨0, 128, 0⟩ q293)
                                                                       have q304 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q299)) (Cash.Proof.mulL _ _ _ _ _ _ q300 q301 q303)
                                                                       have q305 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q284 q285 q288) q304 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                         (@Cash.Proof.right0 ℝ _ q302 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q302) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                       let q306 := Cash.Proof.pre (Cash.L.Lg q152) 1 Cash.Proof.eps
                                                                       have q307 := @Cash.Proof.aLeaf ℝ q8 q306 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q308 := @Cash.Proof.cLeaf ℝ q8 q306 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       let q309 := Cash.Proof.pre (Cash.L.Lg q150) 1 Cash.Proof.eps
                                                                       let q310 := Cash.Proof.leaf ⟨1, 0, 0⟩ q309
                                                                       have q311 := Cash.Proof.left1 _ _ _ _ _ q308 (@Cash.Proof.azr ℝ q8 q310)
                                                                       have q312 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q152) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q150) q213 q307 q311
                                                                       have q313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨39600, 0, 0⟩) (⟨39600, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q309) (@Eq.refl Bool true)
                                                                       have q314 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨39600, 0, 0⟩) (⟨0, 79200, 0⟩) (@Cash.Proof.epsR ℝ q8 q306) (@Eq.refl Bool true)
                                                                       let q315 := Cash.Proof.leaf ⟨39600, 0, 0⟩ q309
                                                                       let q316 := Cash.Proof.leaf ⟨0, 79200, 0⟩ q306
                                                                       have q317 := Cash.Proof.mulL _ _ _ _ _ _ q313 q314 (@Cash.Proof.aj ℝ q8 q315 q316)
                                                                       have q318 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q312)) q317
                                                                       let q320 := Cash.Proof.pre (Real.log q4) 1 Cash.Proof.eps
                                                                       let q321 := Cash.Proof.leaf ⟨1, 0, 0⟩ q320
                                                                       let q322 := Cash.Proof.pre q5 10000 Cash.Proof.eps
                                                                       let q323 := Cash.Proof.leaf ⟨1, 0, 0⟩ q322
                                                                       let q324 := Cash.Proof.pre (Cash.L.Lg q323) 1 Cash.Proof.eps
                                                                       let q325 := Cash.Proof.leaf ⟨0, 1, 0⟩ q324
                                                                       let q326 := Cash.Proof.node q321 q325
                                                                       let q329 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 5000 Cash.Proof.eps)
                                                                       let q331 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 2500 Cash.Proof.eps)
                                                                       let q333 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1250 Cash.Proof.eps)
                                                                       let q335 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 625 Cash.Proof.eps)
                                                                       let q337 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 624 Cash.Proof.eps)
                                                                       let q339 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 312 Cash.Proof.eps)
                                                                       let q343 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 39 Cash.Proof.eps)
                                                                       let q345 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 38 Cash.Proof.eps)
                                                                       let q347 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 19 Cash.Proof.eps)
                                                                       let q349 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 18 Cash.Proof.eps)
                                                                       let q351 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 9 Cash.Proof.eps)
                                                                       let q353 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 8 Cash.Proof.eps)
                                                                       let q355 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 4 Cash.Proof.eps)
                                                                       have q356 := Cash.Proof.preB q5 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q357 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q356 rfl
                                                                       have q359 := fun (q354 : Cash.L.D q355 6) => Cash.L.Product.conflict _ _ _ q357 _ _ _ (Cash.L.refute _ _ q250) (Cash.L.refute _ _ q250) q354 (@Eq.refl Bool true)
                                                                       have q360 := Cash.Proof.preB q5 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q361 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q360 rfl
                                                                       have q363 := fun (q352 : Cash.L.D q353 6) => Cash.L.Product.conflict _ _ _ q361 _ _ _ (Cash.L.refute _ _ q359) (Cash.L.refute _ _ q359) q352 (@Eq.refl Bool true)
                                                                       have q364 := Cash.Proof.preB q5 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q365 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q364 rfl
                                                                       have q367 := fun (q350 : Cash.L.D q351 6) => Cash.L.Product.conflict _ _ _ q365 _ _ _ (Cash.L.refute _ _ q363) (Cash.L.refute _ _ q248) q350 (@Eq.refl Bool true)
                                                                       have q368 := Cash.Proof.preB q5 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q368 rfl
                                                                       have q371 := fun (q348 : Cash.L.D q349 6) => Cash.L.Product.conflict _ _ _ q369 _ _ _ (Cash.L.refute _ _ q367) (Cash.L.refute _ _ q367) q348 (@Eq.refl Bool true)
                                                                       have q372 := Cash.Proof.preB q5 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q373 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q372 rfl
                                                                       have q375 := fun (q346 : Cash.L.D q347 6) => Cash.L.Product.conflict _ _ _ q373 _ _ _ (Cash.L.refute _ _ q371) (Cash.L.refute _ _ q248) q346 (@Eq.refl Bool true)
                                                                       have q376 := Cash.Proof.preB q5 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q377 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q376 rfl
                                                                       have q379 := fun (q344 : Cash.L.D q345 6) => Cash.L.Product.conflict _ _ _ q377 _ _ _ (Cash.L.refute _ _ q375) (Cash.L.refute _ _ q375) q344 (@Eq.refl Bool true)
                                                                       have q380 := Cash.Proof.preB q5 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q381 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q380 rfl
                                                                       have q383 := fun (q342 : Cash.L.D q343 6) => Cash.L.Product.conflict _ _ _ q381 _ _ _ (Cash.L.refute _ _ q379) (Cash.L.refute _ _ q248) q342 (@Eq.refl Bool true)
                                                                       have q384 := Cash.Proof.preB q5 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q385 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q384 rfl
                                                                       have q387 := fun (q341 : Cash.L.D q289 6) => Cash.L.Product.conflict _ _ _ q385 _ _ _ (Cash.L.refute _ _ q383) (Cash.L.refute _ _ q383) q341 (@Eq.refl Bool true)
                                                                       have q389 := fun (q340 : Cash.L.D q290 6) => Cash.L.Product.conflict _ _ _ q292 _ _ _ (Cash.L.refute _ _ q387) (Cash.L.refute _ _ q387) q340 rfl
                                                                       have q390 := Cash.Proof.preB q5 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q391 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q390 rfl
                                                                       have q393 := fun (q338 : Cash.L.D q339 6) => Cash.L.Product.conflict _ _ _ q391 _ _ _ (Cash.L.refute _ _ q389) (Cash.L.refute _ _ q389) q338 (@Eq.refl Bool true)
                                                                       have q394 := Cash.Proof.preB q5 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q394 rfl
                                                                       have q397 := fun (q336 : Cash.L.D q337 6) => Cash.L.Product.conflict _ _ _ q395 _ _ _ (Cash.L.refute _ _ q393) (Cash.L.refute _ _ q393) q336 (@Eq.refl Bool true)
                                                                       have q398 := Cash.Proof.preB q5 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q398 rfl
                                                                       have q401 := fun (q334 : Cash.L.D q335 6) => Cash.L.Product.conflict _ _ _ q399 _ _ _ (Cash.L.refute _ _ q397) (Cash.L.refute _ _ q248) q334 (@Eq.refl Bool true)
                                                                       have q402 := Cash.Proof.preB q5 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q403 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q402 rfl
                                                                       have q405 := fun (q332 : Cash.L.D q333 6) => Cash.L.Product.conflict _ _ _ q403 _ _ _ (Cash.L.refute _ _ q401) (Cash.L.refute _ _ q401) q332 (@Eq.refl Bool true)
                                                                       have q406 := Cash.Proof.preB q5 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q407 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q406 rfl
                                                                       have q409 := fun (q330 : Cash.L.D q331 6) => Cash.L.Product.conflict _ _ _ q407 _ _ _ (Cash.L.refute _ _ q405) (Cash.L.refute _ _ q405) q330 (@Eq.refl Bool true)
                                                                       have q410 := Cash.Proof.preB q5 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q411 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q410 rfl
                                                                       have q413 := fun (q328 : Cash.L.D q329 6) => Cash.L.Product.conflict _ _ _ q411 _ _ _ (Cash.L.refute _ _ q409) (Cash.L.refute _ _ q409) q328 (@Eq.refl Bool true)
                                                                       have q414 := Cash.Proof.preB q5 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps)
                                                                       have q415 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q414 rfl
                                                                       have q417 := fun (q327 : Cash.L.D q323 6) => Cash.L.Product.conflict _ _ _ q415 _ _ _ (Cash.L.refute _ _ q413) (Cash.L.refute _ _ q413) q327 (@Eq.refl Bool true)
                                                                       have q418 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q63 q65) q357
                                                                       have q419 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q418 q361) (@Cash.Proof.normAtom ℝ q8 q5) q365
                                                                       have q420 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q419 q369) (@Cash.Proof.normAtom ℝ q8 q5) q373
                                                                       have q421 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q420 q377) (@Cash.Proof.normAtom ℝ q8 q5) q381
                                                                       have q422 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q421 q385) q292
                                                                       have q423 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q422 q391) q395
                                                                       have q424 := Cash.Proof.powSucc _ _ _ _ _ q423 (@Cash.Proof.normAtom ℝ q8 q5) q399
                                                                       have q425 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q424 q403) q407
                                                                       have q426 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q425 q411) q415
                                                                       have q427 := @Cash.Proof.cLeaf ℝ q8 q322 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q428 := @Cash.Proof.normNeg ℝ _ (q5 ^ 10000 :) q323 (Cash.Proof.leaf ⟨0, 1, 0⟩ q322) q426 q427
                                                                       have q429 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) q428 (@Cash.Proof.ajs ℝ _ _ _)
                                                                       have q430 := And.left (And.right (And.right (And.right (Dial.pay q3))))
                                                                       have q431 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q429 q430
                                                                       have q432 := @Cash.Proof.cLeaf ℝ q8 q322 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q433 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q322) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q323 (Cash.Proof.leaf
                                                                         ⟨0, 1, 0⟩ q35) Cash.Proof.z Cash.Proof.z Cash.Proof.z q432 q36 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q434 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.normAtom ℝ q8 (Real.log q4))
                                                                       have q435 := @Cash.Proof.cLeaf ℝ q8 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q436 := @Cash.Proof.left1 ℝ _ q323 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) Cash.Proof.z q323 q435 (@Cash.Proof.azr ℝ q8 q323)
                                                                       have q437 := @Cash.Proof.cLeaf ℝ q8 q320 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q438 := Cash.Proof.leaf ⟨1, 0, 0⟩ q324
                                                                       have q439 := Cash.Proof.left0 _ _ _ _ _ q437 (@Cash.Proof.azl ℝ q8 q438)
                                                                       have q440 := @Cash.L.topD ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)
                                                                       have q441 := @Cash.Proof.cLeaf ℝ q8 q320 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q442 := @Cash.Proof.cLeaf ℝ q8 q324 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q443 := Cash.Proof.leaf ⟨0, 1, 0⟩ q320
                                                                       have q444 := @Cash.Proof.both ℝ _ q321 q325 q443 q438 Cash.Proof.z Cash.Proof.z Cash.Proof.z q441 q442 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q446 := fun (q319 : Cash.L.D q326 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q323) q434 q436 q439 _ _ 6 1
                                                                         (Cash.L.refute _ _ q417) q440 (Cash.L.negD _ _ 5 q433 (Cash.L.packD _ _ q431)) (Cash.L.negD _ _ _ q444 q319) (@Eq.refl Bool true)
                                                                       have q447 := @Cash.L.unpackD ℝ q8 q326 Cash.Proof.Kind.ge (Cash.L.refute _ _ q446)
                                                                       have q448 := Cash.Proof.hadd _ _ _ _ _ q318 q447 (@Cash.Proof.both ℝ _ q315 q316 q321 q325 _ _ _ (@Cash.Proof.aj ℝ _ q315 q321) (@Cash.Proof.ajs ℝ _ q316 q325)
                                                                         (@Cash.Proof.aj ℝ _ _ _))
                                                                       let q449 := Cash.Proof.pre (Cash.L.Lg q343) 1 Cash.Proof.eps
                                                                       have q450 := @Cash.Proof.aLeaf ℝ q8 q449 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q451 := @Cash.Proof.cLeaf ℝ q8 q449 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q452 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q293)
                                                                       have q453 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q343) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q289) q385 q450
                                                                         (Cash.Proof.left1 _ _ _ _ _ q451 q452)
                                                                       have q454 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q293) rfl
                                                                       have q455 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q8 q449) (@Eq.refl Bool true)
                                                                       let q456 := Cash.Proof.leaf ⟨128, 0, 0⟩ q293
                                                                       let q457 := Cash.Proof.leaf ⟨0, 256, 0⟩ q449
                                                                       have q458 := Cash.Proof.mulL _ _ _ _ _ _ q454 q455 (@Cash.Proof.aj ℝ q8 q456 q457)
                                                                       have q459 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q453)) q458
                                                                       let q461 := Cash.Proof.pre (Cash.L.Lg q335) 1 Cash.Proof.eps
                                                                       let q462 := Cash.Proof.leaf ⟨1, 0, 0⟩ q461
                                                                       let q463 := Cash.Proof.pre (Cash.L.Lg q337) 1 Cash.Proof.eps
                                                                       let q464 := Cash.Proof.node q462 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q463) q244)
                                                                       let q465 := Cash.Proof.leaf ⟨1, 0, 0⟩ q463
                                                                       have q466 := @Cash.Proof.cLeaf ℝ q8 q463 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q467 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q463) q244 q465 q243 Cash.Proof.z Cash.Proof.z Cash.Proof.z q466 q237 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q468 := Cash.Proof.left1 _ _ _ _ _ q467 (@Cash.Proof.azr ℝ q8 q462)
                                                                       have q469 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q337) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q142)
                                                                         (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q335) q399 (@Cash.Proof.aj ℝ q8 q465 q243) q468
                                                                       have q470 := @Cash.L.weaken ℝ _ q335 1 3 rfl (Cash.L.refute _ _ q401)
                                                                       have q471 := fun (q460 : Cash.L.D q464 3) => Cash.L.orClash _ _ _ _ q469 q470 q460
                                                                       have q472 := @Cash.L.unpackD ℝ q8 q464 Cash.Proof.Kind.eq (Cash.L.refute _ _ q471)
                                                                       have q473 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q461) (@Eq.refl Bool true)
                                                                       have q474 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q8 q463) (@Eq.refl Bool true)
                                                                       have q475 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q8 q236) rfl
                                                                       let q476 := Cash.Proof.leaf ⟨0, 16, 0⟩ q463
                                                                       let q477 := Cash.Proof.leaf ⟨0, 16, 0⟩ q236
                                                                       have q478 := Cash.Proof.mulL _ _ _ _ _ _ q474 q475 (@Cash.Proof.aj ℝ q8 q476 q477)
                                                                       let q479 := Cash.Proof.leaf ⟨16, 0, 0⟩ q461
                                                                       have q480 := @Cash.Proof.aj ℝ q8 q479 (Cash.Proof.node q476 q477)
                                                                       have q481 := Cash.Proof.heqMul _ _ _ q472 (Cash.Proof.mulL _ _ _ _ _ _ q473 q478 q480)
                                                                       have q482 := Cash.Proof.hadd _ _ _ _ _ q459 q481 (@Cash.Proof.right0 ℝ _ q479 _ _ _ _ (@Cash.Proof.left0 ℝ _ q456 q457 q479 _ _ (@Cash.Proof.aj ℝ _ q456 q479)
                                                                         (@Cash.Proof.aj ℝ _ _ q457)) (@Cash.Proof.aj ℝ _ _ _))
                                                                       let q484 := Cash.Proof.pre (Cash.L.Lg q129) 1 Cash.Proof.eps
                                                                       let q485 := Cash.Proof.leaf ⟨1, 0, 0⟩ q484
                                                                       let q486 := Cash.Proof.pre (Cash.L.Lg q131) 1 Cash.Proof.eps
                                                                       let q487 := Cash.Proof.node (Cash.Proof.node q485 q244) (Cash.Proof.leaf ⟨0, 1, 0⟩ q486)
                                                                       let q488 := Cash.Proof.leaf ⟨1, 0, 0⟩ q486
                                                                       have q489 := Cash.Proof.left1 _ _ _ _ _ q237 (@Cash.Proof.azr ℝ q8 q485)
                                                                       have q490 := @Cash.Proof.cLeaf ℝ q8 q486 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q491 := Cash.Proof.both _ _ _ _ _ _ _ q489 q490 (@Cash.Proof.azr ℝ q8 q485)
                                                                       have q492 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q131) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q142)
                                                                         (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q129) q77 (@Cash.Proof.ajs ℝ q8 q488 q243) q491
                                                                       have q493 := @Cash.L.weaken ℝ _ q129 1 3 rfl (Cash.L.refute _ _ q260)
                                                                       have q494 := fun (q483 : Cash.L.D q487 3) => Cash.L.orClash _ _ _ _ q492 q493 q483
                                                                       have q495 := @Cash.L.unpackD ℝ q8 q487 Cash.Proof.Kind.eq (Cash.L.refute _ _ q494)
                                                                       have q496 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q486) rfl
                                                                       have q497 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q484) (@Eq.refl Bool true)
                                                                       have q498 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q236) rfl
                                                                       let q499 := Cash.Proof.leaf ⟨0, 4, 0⟩ q484
                                                                       let q500 := Cash.Proof.leaf ⟨4, 0, 0⟩ q236
                                                                       have q501 := Cash.Proof.mulL _ _ _ _ _ _ q497 q498 (@Cash.Proof.aj ℝ q8 q499 q500)
                                                                       let q502 := Cash.Proof.leaf ⟨4, 0, 0⟩ q486
                                                                       have q503 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q499 q500) q502
                                                                       have q504 := Cash.Proof.heqMul _ _ _ q495 (Cash.Proof.mulL _ _ _ _ _ _ q501 q496 q503)
                                                                       let q505 := Cash.Proof.node q456 q479
                                                                       let q506 := Cash.Proof.node q505 q499
                                                                       have q507 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q505 q499) (@Cash.Proof.aj ℝ q8 q506 q457)
                                                                       have q508 := @Cash.Proof.aLeaf ℝ q8 q236 (⟨0, 16, 0⟩) (⟨4, 0, 0⟩) (⟨0, 12, 0⟩) rfl
                                                                       let q509 := Cash.Proof.leaf ⟨0, 12, 0⟩ q236
                                                                       have q510 := Cash.Proof.left1 _ _ _ _ _ q508 (@Cash.Proof.aj ℝ q8 q476 q509)
                                                                       let q511 := Cash.Proof.node q506 q457
                                                                       let q512 := Cash.Proof.node q476 q509
                                                                       have q513 := Cash.Proof.both _ _ _ _ _ _ _ q507 q510 (@Cash.Proof.aj ℝ q8 q511 q512)
                                                                       have q514 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q511 q512) q502
                                                                       have q515 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q482 q504 (Cash.Proof.right0 _ _ _ _ _ q513 q514)
                                                                       let q517 := Cash.Proof.leaf ⟨1, 0, 0⟩ q449
                                                                       let q518 := Cash.Proof.pre (Cash.L.Lg q345) 1 Cash.Proof.eps
                                                                       let q519 := Cash.Proof.node (Cash.Proof.node q517 q244) (Cash.Proof.leaf ⟨0, 1, 0⟩ q518)
                                                                       let q520 := Cash.Proof.leaf ⟨1, 0, 0⟩ q518
                                                                       have q521 := @Cash.Proof.left1 ℝ _ q517 q244 q243 Cash.Proof.z q517 q237 (@Cash.Proof.azr ℝ q8 q517)
                                                                       have q522 := @Cash.Proof.cLeaf ℝ q8 q518 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q523 := @Cash.Proof.both ℝ _ (Cash.Proof.node q517 q244) (Cash.Proof.leaf ⟨0, 1, 0⟩ q518) q243 q520 q517 Cash.Proof.z q517 q521 q522 (@Cash.Proof.azr ℝ q8 q517)
                                                                       have q524 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q345) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q142)
                                                                         (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q343) q381 (@Cash.Proof.ajs ℝ q8 q520 q243) q523
                                                                       have q525 := @Cash.L.weaken ℝ _ q343 1 3 rfl (Cash.L.refute _ _ q383)
                                                                       have q526 := fun (q516 : Cash.L.D q519 3) => Cash.L.orClash _ _ _ _ q524 q525 q516
                                                                       have q527 := @Cash.L.unpackD ℝ q8 q519 Cash.Proof.Kind.eq (Cash.L.refute _ _ q526)
                                                                       have q528 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q8 q518) rfl
                                                                       have q529 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q449) rfl
                                                                       have q530 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q8 q236) rfl
                                                                       let q531 := Cash.Proof.leaf ⟨256, 0, 0⟩ q449
                                                                       let q532 := Cash.Proof.leaf ⟨0, 256, 0⟩ q236
                                                                       have q533 := Cash.Proof.mulL _ _ _ _ _ _ q529 q530 (@Cash.Proof.aj ℝ q8 q531 q532)
                                                                       let q534 := Cash.Proof.leaf ⟨0, 256, 0⟩ q518
                                                                       have q535 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q531 q532) q534
                                                                       have q536 := Cash.Proof.heqMul _ _ _ q527 (Cash.Proof.mulL _ _ _ _ _ _ q533 q528 q535)
                                                                       have q537 := @Cash.Proof.cLeaf ℝ q8 q449 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                                                       have q538 := @Cash.Proof.left1 ℝ _ q506 q457 q531 Cash.Proof.z q506 q537 (@Cash.Proof.azr ℝ q8 q506)
                                                                       have q539 := @Cash.Proof.aLeaf ℝ q8 q236 (⟨0, 12, 0⟩) (⟨0, 256, 0⟩) (⟨0, 268, 0⟩) rfl
                                                                       let q540 := Cash.Proof.leaf ⟨0, 268, 0⟩ q236
                                                                       have q541 := Cash.Proof.left1 _ _ _ _ _ q539 (@Cash.Proof.aj ℝ q8 q476 q540)
                                                                       let q542 := Cash.Proof.node q476 q540
                                                                       have q543 := Cash.Proof.both _ _ _ _ _ _ _ q538 q541 (@Cash.Proof.aj ℝ q8 q506 q542)
                                                                       let q544 := Cash.Proof.node q502 q534
                                                                       have q545 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q506 q542) q544
                                                                       have q546 := Cash.Proof.both _ _ _ _ _ _ _ q543 (@Cash.Proof.aj ℝ q8 q502 q534) q545
                                                                       have q547 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q515 q536 q546
                                                                       let q548 := Cash.Proof.node q315 q321
                                                                       let q549 := Cash.Proof.node q548 q506
                                                                       have q550 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q548 q506) (@Cash.Proof.aj ℝ q8 q549 q542)
                                                                       let q551 := Cash.Proof.node q549 q542
                                                                       have q552 := Cash.Proof.right0 _ _ _ _ _ q550 (@Cash.Proof.aj ℝ q8 q551 q544)
                                                                       have q553 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q551 q544) (Cash.Proof.node q325 q316)
                                                                       have q554 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q448 q547 (Cash.Proof.left0 _ _ _ _ _ q552 q553)
                                                                       let q555 := Cash.Proof.pre (Cash.L.Lg q355) 1 Cash.Proof.eps
                                                                       have q556 := @Cash.Proof.aLeaf ℝ q8 q555 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q557 := @Cash.Proof.cLeaf ℝ q8 q555 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       let q558 := Cash.Proof.pre (Cash.L.Lg q353) 1 Cash.Proof.eps
                                                                       let q559 := Cash.Proof.leaf ⟨1, 0, 0⟩ q558
                                                                       have q560 := Cash.Proof.left1 _ _ _ _ _ q557 (@Cash.Proof.azr ℝ q8 q559)
                                                                       have q561 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q355) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q353) q361 q556 q560
                                                                       have q562 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q558) (@Eq.refl Bool true)
                                                                       have q563 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q8 q555) (@Eq.refl Bool true)
                                                                       let q564 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q558
                                                                       let q565 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q555
                                                                       have q566 := Cash.Proof.mulL _ _ _ _ _ _ q562 q563 (@Cash.Proof.aj ℝ q8 q564 q565)
                                                                       have q567 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q561)) q566
                                                                       let q568 := Cash.Proof.pre (Cash.L.Lg q339) 1 Cash.Proof.eps
                                                                       have q569 := @Cash.Proof.aLeaf ℝ q8 q568 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q570 := @Cash.Proof.cLeaf ℝ q8 q568 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q571 := @Cash.Proof.left1 ℝ _ q465 (Cash.Proof.leaf ⟨0, 2, 0⟩ q568) (Cash.Proof.leaf ⟨2, 0, 0⟩ q568) Cash.Proof.z q465 q570 (@Cash.Proof.azr ℝ q8 q465)
                                                                       have q572 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q339) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q337) q395 q569 q571
                                                                       have q573 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q463) rfl
                                                                       have q574 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q8 q568) (@Eq.refl Bool true)
                                                                       let q575 := Cash.Proof.leaf ⟨16, 0, 0⟩ q463
                                                                       let q576 := Cash.Proof.leaf ⟨0, 32, 0⟩ q568
                                                                       have q577 := Cash.Proof.mulL _ _ _ _ _ _ q573 q574 (@Cash.Proof.aj ℝ q8 q575 q576)
                                                                       have q578 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q572)) q577
                                                                       have q581 := fun (q579 : Cash.L.D q246 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q146)
                                                                         (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q142) q235 q240 _ _ 6 1 (Cash.L.refute _ _ q223) (@Cash.L.topD ℝ q8 q142) (Cash.L.negD _ _ 5 q233 (Cash.L.packD _ _ q230))
                                                                         (@Cash.L.negD ℝ _ q246 _ 2 q245 q579) rfl
                                                                       have q582 := @Cash.L.unpackD ℝ q8 q246 Cash.Proof.Kind.ge (Cash.L.refute _ _ q581)
                                                                       have q583 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9900, 0, 0⟩) (⟨9900, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q236) rfl
                                                                       have q584 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9900, 0, 0⟩) (⟨0, 9900, 0⟩) (@Cash.Proof.epsR ℝ q8 q238) (@Eq.refl Bool true)
                                                                       let q585 := Cash.Proof.leaf ⟨9900, 0, 0⟩ q236
                                                                       let q586 := Cash.Proof.leaf ⟨0, 9900, 0⟩ q238
                                                                       have q587 := Cash.Proof.mulL _ _ _ _ _ _ q583 q584 (@Cash.Proof.aj ℝ q8 q585 q586)
                                                                       have q588 := Cash.Proof.hmul _ _ _ _ _ q582 (@Cash.Proof.hpos ℝ q8 (⟨9900, 0, 0⟩) rfl) q587
                                                                       have q589 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q578 q588 (@Cash.Proof.both ℝ _ q575 q576 q585 q586 _ _ _ (@Cash.Proof.aj ℝ _ q575 q585)
                                                                         (@Cash.Proof.ajs ℝ _ q576 q586) (@Cash.Proof.aj ℝ _ _ _))
                                                                       have q590 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (Real.log q4)) q441
                                                                       let q591 := Cash.Proof.pre (Real.log q4⁻¹) 1 Cash.Proof.eps
                                                                       have q592 := @Cash.Proof.cLeaf ℝ q8 q591 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q593 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (Real.log q4⁻¹)) q592
                                                                       let q594 := Cash.Proof.leaf ⟨0, 1, 0⟩ q591
                                                                       have q595 := Cash.Proof.normSub _ _ _ _ _ q590 q593 (@Cash.Proof.aj ℝ q8 q443 q594)
                                                                       have q596 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q595 (And.right (And.right (Cash.L.Rules.inv q4)))
                                                                       have q597 := @Cash.Proof.cLeaf ℝ q8 q591 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q598 := Cash.Proof.leaf ⟨1, 0, 0⟩ q591
                                                                       have q599 := @Cash.Proof.both ℝ _ q443 q594 q321 q598 Cash.Proof.z Cash.Proof.z Cash.Proof.z q437 q597 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q600 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q321 q598) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q599 (Cash.L.packD _ _ q596))
                                                                       have q601 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q320) (@Eq.refl Bool true)
                                                                       have q602 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q591) (@Eq.refl Bool true)
                                                                       have q603 := @Cash.Proof.mulL ℝ _ q321 q598 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q443 q594 (Cash.Proof.node q443 q594) q601 q602 (@Cash.Proof.aj ℝ q8 q443 q594)
                                                                       have q604 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q589 (Cash.Proof.heqMul _ _ _ q600 q603) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q443 q594 _ _ _
                                                                         (@Cash.Proof.ajs ℝ _ _ q443) (@Cash.Proof.aj ℝ _ _ q594)) (@Cash.Proof.aj ℝ _ _ _))
                                                                       let q605 := Cash.Proof.node q575 q585
                                                                       let q606 := Cash.Proof.node q564 q605
                                                                       have q607 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q564 q605) (@Cash.Proof.aj ℝ q8 q443 q606)
                                                                       let q608 := Cash.Proof.node q443 q606
                                                                       have q609 := Cash.Proof.right0 _ _ _ _ _ q607 (@Cash.Proof.aj ℝ q8 q608 q594)
                                                                       let q610 := Cash.Proof.node q586 q576
                                                                       have q611 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q608 q594) (Cash.Proof.node q610 q565)
                                                                       have q612 := Cash.Proof.both _ _ _ _ _ _ _ q609 (@Cash.Proof.ajs ℝ q8 q565 q610) q611
                                                                       have q613 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q567 q604 q612
                                                                       have q614 := @Cash.Proof.left1 ℝ _ q315 q321 q443 Cash.Proof.z q315 q441 (@Cash.Proof.azr ℝ q8 q315)
                                                                       let q615 := Cash.Proof.node q315 q506
                                                                       have q616 := @Cash.Proof.left0 ℝ _ q548 q506 q443 q315 q615 q614 (@Cash.Proof.aj ℝ q8 q315 q506)
                                                                       have q617 := @Cash.Proof.cLeaf ℝ q8 q463 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                                                       have q618 := @Cash.Proof.aLeaf ℝ q8 q236 (⟨0, 268, 0⟩) (⟨9900, 0, 0⟩) (⟨9632, 0, 0⟩) rfl
                                                                       let q619 := Cash.Proof.leaf ⟨9632, 0, 0⟩ q236
                                                                       have q620 := Cash.Proof.both _ _ _ _ _ _ _ q617 q618 (@Cash.Proof.azl ℝ q8 q619)
                                                                       have q621 := Cash.Proof.right1 _ _ _ _ _ q620 (@Cash.Proof.aj ℝ q8 q564 q619)
                                                                       let q622 := Cash.Proof.node q564 q619
                                                                       have q623 := Cash.Proof.both _ _ _ _ _ _ _ q616 q621 (@Cash.Proof.aj ℝ q8 q615 q622)
                                                                       let q624 := Cash.Proof.node q534 q594
                                                                       have q625 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q534 q594) (@Cash.Proof.aj ℝ q8 q502 q624)
                                                                       let q626 := Cash.Proof.node q502 q624
                                                                       have q627 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q615 q622) q626
                                                                       let q628 := Cash.Proof.node q576 q325
                                                                       have q629 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q325 q576) (@Cash.Proof.aj ℝ q8 q628 q316)
                                                                       let q630 := Cash.Proof.node q628 q316
                                                                       have q631 := Cash.Proof.right1 _ _ _ _ _ q629 (@Cash.Proof.aj ℝ q8 q586 q630)
                                                                       let q632 := Cash.Proof.node q586 q630
                                                                       have q633 := Cash.Proof.right0 _ _ _ _ _ q631 (@Cash.Proof.aj ℝ q8 q632 q565)
                                                                       have q634 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q623 q625 q627) q633 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q635 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q554 q613 q634
                                                                       have q636 := @Cash.Proof.cLeaf ℝ q8 q293 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                                                       have q637 := @Cash.Proof.right0 ℝ _ q456 q479 (Cash.Proof.leaf ⟨0, 128, 0⟩ q293) Cash.Proof.z q479 q636 (@Cash.Proof.azl ℝ q8 q479)
                                                                       have q638 := Cash.Proof.right0 _ _ _ _ _ q637 (@Cash.Proof.aj ℝ q8 q479 q499)
                                                                       let q639 := Cash.Proof.node q479 q499
                                                                       have q640 := Cash.Proof.right1 _ _ _ _ _ q638 (@Cash.Proof.aj ℝ q8 q315 q639)
                                                                       let q641 := Cash.Proof.node q315 q639
                                                                       have q642 := Cash.Proof.right0 _ _ _ _ _ q640 (@Cash.Proof.aj ℝ q8 q641 q622)
                                                                       let q643 := Cash.Proof.node (Cash.Proof.leaf ⟨270866931852365005898630703, 0, 892849999999⟩ Cash.Proof.eps) q302
                                                                       let q644 := Cash.Proof.node q641 q622
                                                                       have q645 := Cash.Proof.left1 _ _ _ _ _ q642 (@Cash.Proof.aj ℝ q8 q643 q644)
                                                                       let q646 := Cash.Proof.node q643 q644
                                                                       have q647 := Cash.Proof.right0 _ _ _ _ _ q645 (@Cash.Proof.aj ℝ q8 q646 q626)
                                                                       have q648 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 7815567480043163874, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q565
                                                                       let q649 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 7815567480043163874, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q565
                                                                       have q650 := Cash.Proof.right1 _ _ _ _ _ q648 (@Cash.Proof.aj ℝ q8 q632 q649)
                                                                       have q651 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q646 q626) (Cash.Proof.node q632 q649)
                                                                       have q652 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q305 q635 (Cash.Proof.both _ _ _ _ _ _ _ q647 q650 q651)
                                                                       let q654 := Cash.Proof.pre (Cash.L.Lg q47) 1 Cash.Proof.eps
                                                                       let q655 := Cash.Proof.leaf ⟨1, 0, 0⟩ q654
                                                                       let q656 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                                                       let q657 := Cash.Proof.node q655 (Cash.Proof.node q656 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                                                       have q660 := @Cash.Proof.cLeaf ℝ q8 q654 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q661 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q662 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q663 := Cash.Proof.both _ _ _ _ _ _ _ q661 q662 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q664 := Cash.Proof.both _ _ _ _ _ _ _ q660 q663 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q665 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q655
                                                                       have q666 := @Cash.Proof.cLeaf ℝ q8 q654 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q667 := Cash.Proof.both _ _ _ _ _ _ _ q666 (@Cash.Proof.left1 ℝ _ q14 _ _ _ q14 q276 (@Cash.Proof.azr ℝ q8 q14)) (@Cash.Proof.azl ℝ q8 q14)
                                                                       have q668 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q160 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q47) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12) q94 q665 q667
                                                                       have q672 := @Cash.Proof.aLeaf ℝ q8 q484 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q673 := @Cash.Proof.cLeaf ℝ q8 q484 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       let q674 := Cash.Proof.pre (Cash.L.Lg q127) 1 Cash.Proof.eps
                                                                       let q675 := Cash.Proof.leaf ⟨1, 0, 0⟩ q674
                                                                       have q676 := Cash.Proof.left0 _ _ _ _ _ q673 (@Cash.Proof.azl ℝ q8 q675)
                                                                       have q677 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q129) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q127) q80 q672 q676
                                                                       have q678 := @Cash.Proof.cLeaf ℝ q8 q674 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q679 := Cash.Proof.both _ _ _ _ _ _ _ q673 q678 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q680 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q484) rfl
                                                                       have q681 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q674) rfl
                                                                       let q682 := Cash.Proof.leaf ⟨0, 1, 1⟩ q674
                                                                       have q683 := Cash.Proof.mulL _ _ _ _ _ _ q680 q681 (@Cash.Proof.aj ℝ q8 q485 q682)
                                                                       have q684 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q683 (Cash.L.negD _ _ 4 q679 (Cash.L.packD _ _ q677))
                                                                       have q685 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q485 q682) Cash.Proof.Kind.eq q684
                                                                       have q686 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q484) rfl
                                                                       have q687 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q8 q674) rfl
                                                                       let q688 := Cash.Proof.leaf ⟨4, 0, 0⟩ q484
                                                                       let q689 := Cash.Proof.leaf ⟨0, 2, 0⟩ q674
                                                                       have q690 := Cash.Proof.mulL _ _ _ _ _ _ q686 q687 (@Cash.Proof.aj ℝ q8 q688 q689)
                                                                       let q692 := Cash.Proof.pre (Cash.L.Lg q347) 1 Cash.Proof.eps
                                                                       let q693 := Cash.Proof.pre (Cash.L.Lg q349) 1 Cash.Proof.eps
                                                                       let q694 := Cash.Proof.leaf ⟨1, 0, 0⟩ q693
                                                                       let q695 := Cash.Proof.node q243 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q692) q694)
                                                                       have q696 := @Cash.Proof.cLeaf ℝ q8 q693 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q697 := Cash.Proof.leaf ⟨1, 0, 0⟩ q692
                                                                       have q698 := Cash.Proof.left1 _ _ _ _ _ q696 (@Cash.Proof.azr ℝ q8 q697)
                                                                       have q699 := Cash.Proof.both _ _ _ _ _ _ _ q237 q698 (@Cash.Proof.azl ℝ q8 q697)
                                                                       have q700 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q349) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q142)
                                                                         (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q347) q373 (@Cash.Proof.ajs ℝ q8 q694 q243) q699
                                                                       have q701 := @Cash.L.weaken ℝ _ q347 1 3 rfl (Cash.L.refute _ _ q375)
                                                                       have q702 := @Cash.Proof.cLeaf ℝ q8 q692 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q703 := @Cash.Proof.cLeaf ℝ q8 q693 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q704 := Cash.Proof.both _ _ _ _ _ _ _ q702 q703 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q705 := Cash.Proof.both _ _ _ _ _ _ _ q241 q704 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q707 := fun (q691 : Cash.L.D q695 3) => Cash.L.orClash _ _ _ _ q700 q701 (Cash.L.negD _ _ _ q705 q691)
                                                                       have q708 := @Cash.L.unpackD ℝ q8 q695 Cash.Proof.Kind.eq (Cash.L.refute _ _ q707)
                                                                       have q709 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q8 q236) rfl
                                                                       have q710 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q692) rfl
                                                                       have q711 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q8 q693) rfl
                                                                       have q712 := Cash.Proof.mulL _ _ _ _ _ _ q710 q711 (@Cash.Proof.aj ℝ _ _ _)
                                                                       let q713 := Cash.Proof.leaf ⟨0, 512, 0⟩ q236
                                                                       let q714 := Cash.Proof.leaf ⟨512, 0, 0⟩ q692
                                                                       let q715 := Cash.Proof.leaf ⟨0, 512, 0⟩ q693
                                                                       have q716 := @Cash.Proof.aj ℝ q8 q713 (Cash.Proof.node q714 q715)
                                                                       have q717 := Cash.Proof.heqMul _ _ _ q708 (Cash.Proof.mulL _ _ _ _ _ _ q709 q712 q716)
                                                                       let q718 := Cash.Proof.pre (Cash.L.Lg q135) 1 Cash.Proof.eps
                                                                       have q719 := @Cash.Proof.aLeaf ℝ q8 q718 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q720 := @Cash.Proof.cLeaf ℝ q8 q718 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       let q721 := Cash.Proof.pre (Cash.L.Lg q133) 1 Cash.Proof.eps
                                                                       let q722 := Cash.Proof.leaf ⟨1, 0, 0⟩ q721
                                                                       have q723 := Cash.Proof.left1 _ _ _ _ _ q720 (@Cash.Proof.azr ℝ q8 q722)
                                                                       have q724 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q135) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q133) q72 q719 q723
                                                                       have q725 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q8 q721) (@Eq.refl Bool true)
                                                                       have q726 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q718) (@Eq.refl Bool true)
                                                                       let q727 := Cash.Proof.leaf ⟨0, 8, 0⟩ q721
                                                                       let q728 := Cash.Proof.leaf ⟨16, 0, 0⟩ q718
                                                                       have q729 := Cash.Proof.mulL _ _ _ _ _ _ q725 q726 (@Cash.Proof.aj ℝ q8 q727 q728)
                                                                       have q730 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q724)) q729
                                                                       let q731 := Cash.Proof.node q714 q727
                                                                       have q732 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q714 q727) (@Cash.Proof.aj ℝ q8 q731 q715)
                                                                       let q733 := Cash.Proof.node q731 q715
                                                                       have q734 := Cash.Proof.left1 _ _ _ _ _ q732 (@Cash.Proof.aj ℝ q8 q713 q733)
                                                                       have q735 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q713 q733) q728
                                                                       have q736 := Cash.Proof.hadd _ _ _ _ _ q717 q730 (Cash.Proof.right0 _ _ _ _ _ q734 q735)
                                                                       let q737 := Cash.Proof.node q689 q731
                                                                       have q738 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q689 q731) (@Cash.Proof.aj ℝ q8 q737 q715)
                                                                       let q739 := Cash.Proof.node q688 q713
                                                                       let q740 := Cash.Proof.node q737 q715
                                                                       have q741 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q688 q713) q738 (@Cash.Proof.aj ℝ q8 q739 q740)
                                                                       have q742 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q739 q740) q728
                                                                       have q743 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q685 q690) q736 (Cash.Proof.right0 _ _ _ _ _ q741 q742)
                                                                       have q744 := @Cash.Proof.aLeaf ℝ q8 q236 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q745 := @Cash.Proof.cLeaf ℝ q8 q236 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       let q746 := Cash.Proof.pre (Cash.L.Lg q139) 1 Cash.Proof.eps
                                                                       let q747 := Cash.Proof.leaf ⟨1, 0, 0⟩ q746
                                                                       have q748 := Cash.Proof.left0 _ _ _ _ _ q745 (@Cash.Proof.azl ℝ q8 q747)
                                                                       have q749 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q142) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q139) q65 q744 q748
                                                                       have q750 := @Cash.Proof.cLeaf ℝ q8 q746 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q751 := Cash.Proof.both _ _ _ _ _ _ _ q745 q750 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q752 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q236) rfl
                                                                       have q753 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q746) rfl
                                                                       have q754 := Cash.Proof.mulL _ _ _ _ _ _ q752 q753 (@Cash.Proof.aj ℝ _ q243 _)
                                                                       have q755 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q754 (Cash.L.negD _ _ 4 q751 (Cash.L.packD _ _ q749))
                                                                       have q756 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q243 (Cash.Proof.leaf ⟨0, 1, 1⟩ q746)) Cash.Proof.Kind.eq q755
                                                                       have q757 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8128, 0⟩) (⟨0, 8128, 0⟩) (@Cash.Proof.epsR ℝ q8 q236) rfl
                                                                       have q758 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8128, 0⟩) (⟨4064, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q746) rfl
                                                                       have q759 := Cash.Proof.mulL _ _ _ _ _ _ q757 q758 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q760 := @Cash.Proof.aLeaf ℝ q8 q236 (⟨0, 512, 0⟩) (⟨0, 8128, 0⟩) (⟨0, 8640, 0⟩) rfl
                                                                       let q761 := Cash.Proof.leaf ⟨0, 8640, 0⟩ q236
                                                                       have q762 := Cash.Proof.left1 _ _ _ _ _ q760 (@Cash.Proof.aj ℝ q8 q688 q761)
                                                                       let q763 := Cash.Proof.leaf ⟨4064, 0, 0⟩ q746
                                                                       let q764 := Cash.Proof.node q737 q763
                                                                       have q765 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q737 q763) (@Cash.Proof.aj ℝ q8 q764 q715)
                                                                       let q766 := Cash.Proof.node q688 q761
                                                                       let q767 := Cash.Proof.node q764 q715
                                                                       have q768 := Cash.Proof.both _ _ _ _ _ _ _ q762 q765 (@Cash.Proof.aj ℝ q8 q766 q767)
                                                                       have q769 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q766 q767) q728
                                                                       have q770 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q743 (Cash.Proof.heqMul _ _ _ q756 q759) (Cash.Proof.left0 _ _ _ _ _ q768 q769)
                                                                       let q771 := Cash.Proof.node q655 q764
                                                                       have q772 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q655 q764) (@Cash.Proof.aj ℝ q8 q771 q715)
                                                                       let q773 := Cash.Proof.node q771 q715
                                                                       have q774 := Cash.Proof.right1 _ _ _ _ _ q772 (@Cash.Proof.aj ℝ q8 q766 q773)
                                                                       let q775 := Cash.Proof.node q656 q728
                                                                       have q776 := @Cash.Proof.aj ℝ q8 q775 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q777 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q656 q728) q776
                                                                       let q778 := Cash.Proof.node q775 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q779 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q766 q773) q778
                                                                       let q782 := Cash.Proof.pre (Cash.L.Lg q351) 1 Cash.Proof.eps
                                                                       let q783 := Cash.Proof.node (Cash.Proof.node q559 q243) (Cash.Proof.leaf ⟨0, 1, 0⟩ q782)
                                                                       have q784 := @Cash.Proof.cLeaf ℝ q8 q558 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q785 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q558) q244 q559 q243 Cash.Proof.z Cash.Proof.z Cash.Proof.z q784 q237 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       let q786 := Cash.Proof.leaf ⟨1, 0, 0⟩ q782
                                                                       have q787 := Cash.Proof.left0 _ _ _ _ _ q785 (@Cash.Proof.azl ℝ q8 q786)
                                                                       have q788 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q353) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q142)
                                                                         (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q351) q365 (@Cash.Proof.aj ℝ q8 q559 q243) q787
                                                                       have q789 := @Cash.L.weaken ℝ _ q351 1 3 rfl (Cash.L.refute _ _ q367)
                                                                       have q790 := @Cash.Proof.cLeaf ℝ q8 q782 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q791 := @Cash.Proof.cLeaf ℝ q8 q558 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q792 := @Cash.Proof.both ℝ _ q559 q243 (Cash.Proof.leaf ⟨0, 1, 0⟩ q558) q244 Cash.Proof.z Cash.Proof.z Cash.Proof.z q791 q241 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q793 := Cash.Proof.both _ _ _ _ _ _ _ q792 q790 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q795 := fun (q781 : Cash.L.D q783 3) => Cash.L.orClash _ _ _ _ q788 q789 (Cash.L.negD _ _ _ q793 q781)
                                                                       have q796 := @Cash.L.unpackD ℝ q8 q783 Cash.Proof.Kind.eq (Cash.L.refute _ _ q795)
                                                                       have q797 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q782) rfl
                                                                       have q798 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q8 q558) rfl
                                                                       have q799 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q8 q236) rfl
                                                                       let q800 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q558
                                                                       let q801 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q236
                                                                       have q802 := Cash.Proof.mulL _ _ _ _ _ _ q798 q799 (@Cash.Proof.aj ℝ q8 q800 q801)
                                                                       let q803 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q782
                                                                       have q804 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q800 q801) q803
                                                                       have q805 := Cash.Proof.heqMul _ _ _ q796 (Cash.Proof.mulL _ _ _ _ _ _ q802 q797 q804)
                                                                       have q806 := @Cash.Proof.aLeaf ℝ q8 q236 (⟨0, 8640, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 9664, 0⟩) rfl
                                                                       let q807 := Cash.Proof.leaf ⟨0, 9664, 0⟩ q236
                                                                       have q808 := Cash.Proof.right1 _ _ _ _ _ q806 (@Cash.Proof.aj ℝ q8 q800 q807)
                                                                       let q809 := Cash.Proof.node q800 q807
                                                                       have q810 := Cash.Proof.left1 _ _ _ _ _ q808 (@Cash.Proof.aj ℝ q8 q688 q809)
                                                                       let q811 := Cash.Proof.node q771 q803
                                                                       have q812 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q771 q803) (@Cash.Proof.aj ℝ q8 q811 q715)
                                                                       let q813 := Cash.Proof.node q688 q809
                                                                       let q814 := Cash.Proof.node q811 q715
                                                                       have q815 := Cash.Proof.both _ _ _ _ _ _ _ q810 q812 (@Cash.Proof.aj ℝ q8 q813 q814)
                                                                       have q816 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q813 q814) q778
                                                                       have q820 := fun (q818 : Cash.L.D q201 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q157) q170 q172 q200 _ _ _ _
                                                                         (@Cash.L.topD ℝ q8 q157) q175 q194 q818 rfl
                                                                       have q821 := @Cash.L.unpackD ℝ q8 q201 Cash.Proof.Kind.ge (Cash.L.refute _ _ q820)
                                                                       have q822 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨316800, 0, 0⟩) (⟨0, 1900800, 0⟩) q280 rfl
                                                                       have q823 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨316800, 0, 0⟩) (⟨316800, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q197) (@Eq.refl Bool true)
                                                                       have q824 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                       have q825 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨316800, 0, 0⟩) (⟨0, 316800, 0⟩) q824 (@Eq.refl Bool true)
                                                                       let q826 := Cash.Proof.leaf ⟨316800, 0, 0⟩ q197
                                                                       have q827 := @Cash.Proof.aj ℝ q8 q826 (Cash.Proof.leaf ⟨0, 316800, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q828 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q826 (Cash.Proof.leaf ⟨0, 316800, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1900800, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q829 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q823 q825 q827) q822 q828
                                                                       have q830 := Cash.Proof.hmul _ _ _ _ _ q821 (@Cash.Proof.hpos ℝ q8 (⟨316800, 0, 0⟩) rfl) q829
                                                                       have q831 := @Cash.Proof.aLeaf ℝ q8 q721 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q832 := @Cash.Proof.cLeaf ℝ q8 q721 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q833 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q721) q488 (Cash.Proof.leaf ⟨2, 0, 0⟩ q721) Cash.Proof.z q488 q832 (@Cash.Proof.azl ℝ q8 q488)
                                                                       have q834 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q133) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q131) q75 q831 q833
                                                                       have q835 := @Cash.Proof.cLeaf ℝ q8 q486 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q836 := Cash.Proof.both _ _ _ _ _ _ _ q832 q835 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q837 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q721) rfl
                                                                       have q838 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q486) rfl
                                                                       let q839 := Cash.Proof.leaf ⟨0, 1, 1⟩ q486
                                                                       have q840 := Cash.Proof.mulL _ _ _ _ _ _ q837 q838 (@Cash.Proof.aj ℝ q8 q722 q839)
                                                                       have q841 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q840 (Cash.L.negD _ _ 4 q836 (Cash.L.packD _ _ q834))
                                                                       have q842 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q722 q839) Cash.Proof.Kind.eq q841
                                                                       have q843 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q721) rfl
                                                                       have q844 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨8, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q486) rfl
                                                                       let q845 := Cash.Proof.leaf ⟨8, 0, 0⟩ q721
                                                                       let q846 := Cash.Proof.leaf ⟨0, 4, 0⟩ q486
                                                                       have q847 := Cash.Proof.mulL _ _ _ _ _ _ q843 q844 (@Cash.Proof.aj ℝ q8 q845 q846)
                                                                       have q848 := @Cash.Proof.aLeaf ℝ q8 q782 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q849 := @Cash.Proof.cLeaf ℝ q8 q782 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q850 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q782) q694 (Cash.Proof.leaf ⟨2, 0, 0⟩ q782) Cash.Proof.z q694 q849 (@Cash.Proof.azl ℝ q8 q694)
                                                                       have q851 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q351) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q349) q369 q848 q850
                                                                       have q852 := Cash.Proof.both _ _ _ _ _ _ _ q849 q703 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q853 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q782) rfl
                                                                       have q854 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q693) rfl
                                                                       have q855 := Cash.Proof.mulL _ _ _ _ _ _ q853 q854 (@Cash.Proof.aj ℝ _ q786 _)
                                                                       have q856 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q855 (Cash.L.negD _ _ 4 q852 (Cash.L.packD _ _ q851))
                                                                       have q857 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q786 (Cash.Proof.leaf ⟨0, 1, 1⟩ q693)) Cash.Proof.Kind.eq q856
                                                                       have q858 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q8 q782) rfl
                                                                       have q859 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q693) rfl
                                                                       have q860 := Cash.Proof.mulL _ _ _ _ _ _ q858 q859 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q861 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q842 q847) (Cash.Proof.heqMul _ _ _ q857 q860) (@Cash.Proof.both ℝ _ q845 q846 _ _ _ _ _
                                                                         (@Cash.Proof.aj ℝ _ q845 _) (@Cash.Proof.aj ℝ _ q846 _) (@Cash.Proof.aj ℝ _ _ _))
                                                                       let q862 := Cash.Proof.node q846 (Cash.Proof.leaf ⟨512, 0, 0⟩ q693)
                                                                       let q863 := Cash.Proof.node q826 q862
                                                                       have q864 := @Cash.Proof.aj ℝ q8 q863 (Cash.Proof.leaf ⟨0, 316800, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q865 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q826 q862) q864
                                                                       let q866 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q782
                                                                       let q867 := Cash.Proof.node q845 q866
                                                                       let q868 := Cash.Proof.node q863 (Cash.Proof.leaf ⟨0, 316800, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q869 := Cash.Proof.right1 _ _ _ _ _ q865 (@Cash.Proof.aj ℝ q8 q867 q868)
                                                                       have q870 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q867 q868) (Cash.Proof.leaf ⟨0, 1900800, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q871 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q830 q861 (Cash.Proof.left0 _ _ _ _ _ q869 q870)
                                                                       have q872 := @Cash.Proof.aLeaf ℝ q8 q692 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q873 := @Cash.Proof.cLeaf ℝ q8 q692 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q874 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q692) q520 (Cash.Proof.leaf ⟨2, 0, 0⟩ q692) Cash.Proof.z q520 q873 (@Cash.Proof.azl ℝ q8 q520)
                                                                       have q875 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q347) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q345) q377 q872 q874
                                                                       have q876 := @Cash.Proof.cLeaf ℝ q8 q518 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q877 := Cash.Proof.both _ _ _ _ _ _ _ q873 q876 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q878 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q692) rfl
                                                                       have q879 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q518) rfl
                                                                       have q880 := Cash.Proof.mulL _ _ _ _ _ _ q878 q879 (@Cash.Proof.aj ℝ _ q697 _)
                                                                       have q881 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q880 (Cash.L.negD _ _ 4 q877 (Cash.L.packD _ _ q875))
                                                                       have q882 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q697 (Cash.Proof.leaf ⟨0, 1, 1⟩ q518)) Cash.Proof.Kind.eq q881
                                                                       have q883 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q8 q692) rfl
                                                                       have q884 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q518) rfl
                                                                       have q885 := Cash.Proof.mulL _ _ _ _ _ _ q883 q884 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q886 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                       have q887 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q886 rfl
                                                                       have q888 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                       have q889 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q888 (@Eq.refl Bool true)
                                                                       have q890 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                                                       have q891 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q892 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q160 q168 (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨15625, 0, 0⟩) rfl) q887 q889
                                                                         (Cash.Proof.left1 _ _ _ _ _ q890 q891) (@Eq.refl Bool true)
                                                                       have q893 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q280 rfl
                                                                       have q894 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q824 rfl
                                                                       have q895 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                         (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q896 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q894 q893 q895) (Cash.L.packD _ _ q892)
                                                                       have q897 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q896
                                                                       have q898 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨316800, 0, 0⟩) (⟨0, 78812236800, 17856⟩) q280 rfl
                                                                       have q899 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨316800, 0, 0⟩) (⟨316800, 0, 0⟩) q824 rfl
                                                                       have q900 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨316800, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                         (Cash.Proof.leaf ⟨0, 78812236800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q901 := Cash.Proof.hmul _ _ _ _ _ q897 (@Cash.Proof.hpos ℝ q8 (⟨316800, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q899 q898 q900)
                                                                       have q902 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q882 q885) q901 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                         (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                       let q904 := Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps
                                                                       let q905 := Cash.Proof.leaf ⟨1, 0, 0⟩ q904
                                                                       let q906 := Cash.Proof.leaf ⟨0, 1, 0⟩ q654
                                                                       let q907 := Cash.Proof.node q905 (Cash.Proof.node q906 q598)
                                                                       have q908 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q4 q4 _ _ (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.normAtom ℝ _ q9))
                                                                         (@Cash.Proof.normAtom ℝ q8 (Real.log q4⁻¹))
                                                                       have q909 := @Cash.Proof.cLeaf ℝ q8 q904 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q910 := @Cash.Proof.left1 ℝ _ q655 q594 q598 Cash.Proof.z q655 q597 (@Cash.Proof.azr ℝ q8 q655)
                                                                       let q911 := Cash.Proof.leaf ⟨0, 1, 0⟩ q904
                                                                       have q912 := @Cash.Proof.both ℝ _ q911 (Cash.Proof.node q655 q594) q905 q598 Cash.Proof.z q655 q655 q909 q910 (@Cash.Proof.azl ℝ q8 q655)
                                                                       have q913 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q26) q908 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q47) q28
                                                                         (@Cash.Proof.aj ℝ q8 q905 q598) q912
                                                                       let q917 := Cash.Proof.leaf ⟨0, 512, 0⟩ q692
                                                                       let q918 := Cash.Proof.leaf ⟨256, 0, 0⟩ q518
                                                                       let q919 := Cash.Proof.node q918 (Cash.Proof.leaf ⟨316800, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       let q920 := Cash.Proof.node q906 q917
                                                                       let q921 := Cash.Proof.node q919 q598
                                                                       have q922 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q917 q906) (@Cash.Proof.aj ℝ q8 q919 q598) (@Cash.Proof.aj ℝ q8 q920 q921)
                                                                       let q923 := Cash.Proof.node q920 q921
                                                                       have q924 := Cash.Proof.right1 _ _ _ _ _ q922 (@Cash.Proof.aj ℝ q8 q905 q923)
                                                                       have q925 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q905 q923) (Cash.Proof.leaf ⟨0, 78812236800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       let q927 := Real.log q6
                                                                       let q928 := Cash.Proof.pre q927 1 Cash.Proof.eps
                                                                       have q929 := @Cash.Proof.cLeaf ℝ q8 q928 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q930 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q927) q929
                                                                       let q931 := Real.log q6⁻¹
                                                                       let q932 := Cash.Proof.pre q931 1 Cash.Proof.eps
                                                                       have q933 := @Cash.Proof.cLeaf ℝ q8 q932 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q934 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q931) q933
                                                                       let q935 := Cash.Proof.leaf ⟨0, 1, 0⟩ q928
                                                                       let q936 := Cash.Proof.leaf ⟨0, 1, 0⟩ q932
                                                                       have q937 := Cash.Proof.normSub _ _ _ _ _ q930 q934 (@Cash.Proof.ajs ℝ q8 q935 q936)
                                                                       have q938 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q937 (And.right (And.right (Cash.L.Rules.inv q6)))
                                                                       have q939 := @Cash.Proof.cLeaf ℝ q8 q932 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q940 := @Cash.Proof.cLeaf ℝ q8 q928 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       let q941 := Cash.Proof.leaf ⟨1, 0, 0⟩ q932
                                                                       let q942 := Cash.Proof.leaf ⟨1, 0, 0⟩ q928
                                                                       have q943 := @Cash.Proof.both ℝ _ q936 q935 q941 q942 Cash.Proof.z Cash.Proof.z Cash.Proof.z q939 q940 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q944 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q941 q942) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q943 (Cash.L.packD _ _ q938))
                                                                       let q945 := Cash.Proof.pre (Cash.L.Lg q333) 1 Cash.Proof.eps
                                                                       have q946 := @Cash.Proof.aLeaf ℝ q8 q945 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q947 := @Cash.Proof.cLeaf ℝ q8 q945 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       let q948 := Cash.Proof.pre (Cash.L.Lg q331) 1 Cash.Proof.eps
                                                                       let q949 := Cash.Proof.leaf ⟨1, 0, 0⟩ q948
                                                                       have q950 := Cash.Proof.left1 _ _ _ _ _ q947 (@Cash.Proof.azr ℝ q8 q949)
                                                                       have q951 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q333) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q331) q407 q946 q950
                                                                       have q952 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q948) (@Eq.refl Bool true)
                                                                       have q953 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q8 q945) (@Eq.refl Bool true)
                                                                       let q954 := Cash.Proof.leaf ⟨4, 0, 0⟩ q948
                                                                       let q955 := Cash.Proof.leaf ⟨0, 8, 0⟩ q945
                                                                       have q956 := Cash.Proof.mulL _ _ _ _ _ _ q952 q953 (@Cash.Proof.aj ℝ q8 q954 q955)
                                                                       have q957 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q951)) q956
                                                                       have q958 := Cash.Proof.hadd _ _ _ _ _ q944 q957 (@Cash.Proof.both ℝ _ q941 q942 q954 q955 _ _ _ (@Cash.Proof.aj ℝ _ q941 q954) (@Cash.Proof.ajs ℝ _ q942 q955)
                                                                         (@Cash.Proof.aj ℝ _ _ _))
                                                                       let q959 := Cash.Proof.node q941 q954
                                                                       let q960 := Cash.Proof.node q921 q959
                                                                       have q961 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q921 q959) (@Cash.Proof.aj ℝ q8 q920 q960)
                                                                       let q962 := Cash.Proof.node q920 q960
                                                                       have q963 := Cash.Proof.left1 _ _ _ _ _ q961 (@Cash.Proof.aj ℝ q8 q905 q962)
                                                                       have q964 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 78812236800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q942
                                                                       let q965 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 78812236800, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q942
                                                                       have q966 := Cash.Proof.right1 _ _ _ _ _ q964 (@Cash.Proof.aj ℝ q8 q955 q965)
                                                                       have q967 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q905 q962) (Cash.Proof.node q955 q965)
                                                                       have q969 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 316800, 0⟩) (⟨316800, 0, 0⟩) rfl
                                                                       have q970 := Cash.Proof.right1 _ _ _ _ _ q969 (@Cash.Proof.azr ℝ q8 q918)
                                                                       have q971 := Cash.Proof.right0 _ _ _ _ _ q970 (@Cash.Proof.aj ℝ q8 q918 q598)
                                                                       let q972 := Cash.Proof.node q918 q598
                                                                       have q973 := Cash.Proof.right0 _ _ _ _ _ q971 (@Cash.Proof.aj ℝ q8 q972 q959)
                                                                       let q974 := Cash.Proof.node q972 q959
                                                                       have q975 := Cash.Proof.left1 _ _ _ _ _ q973 (@Cash.Proof.aj ℝ q8 q863 q974)
                                                                       let q976 := Cash.Proof.node q917 q845
                                                                       have q977 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q845 q917) (@Cash.Proof.aj ℝ q8 q906 q976)
                                                                       let q978 := Cash.Proof.node q906 q976
                                                                       have q979 := Cash.Proof.left0 _ _ _ _ _ q977 (@Cash.Proof.aj ℝ q8 q978 q866)
                                                                       let q980 := Cash.Proof.node q978 q866
                                                                       let q981 := Cash.Proof.node q863 q974
                                                                       have q982 := Cash.Proof.both _ _ _ _ _ _ _ q979 q975 (@Cash.Proof.aj ℝ q8 q980 q981)
                                                                       have q983 := Cash.Proof.right1 _ _ _ _ _ q982 (@Cash.Proof.aj ℝ _ q905 _)
                                                                       have q984 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1900800, 0⟩) (⟨0, 78812236800, 17856⟩)
                                                                         (⟨0, 112754822400, 17856⟩) rfl
                                                                       have q985 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 112754822400, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q942
                                                                       let q986 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 112754822400, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q942
                                                                       have q987 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q984 q985) (@Cash.Proof.aj ℝ q8 q955 q986)
                                                                       have q988 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q905 (Cash.Proof.node q980 q981)) (Cash.Proof.node q955 q986)
                                                                       have q990 := @Cash.Proof.cLeaf ℝ q8 q692 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                                                       have q991 := @Cash.Proof.cLeaf ℝ q8 q721 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                       have q992 := @Cash.Proof.both ℝ _ q714 q727 q917 q845 Cash.Proof.z Cash.Proof.z Cash.Proof.z q990 q991 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q993 := @Cash.Proof.left1 ℝ _ q689 q731 q976 Cash.Proof.z q689 q992 (@Cash.Proof.azr ℝ q8 q689)
                                                                       let q994 := Cash.Proof.node q689 q763
                                                                       have q995 := @Cash.Proof.left0 ℝ _ q737 q763 q976 q689 q994 q993 (@Cash.Proof.aj ℝ q8 q689 q763)
                                                                       have q996 := Cash.Proof.both _ _ _ _ _ _ _ q660 q995 (@Cash.Proof.azl ℝ q8 q994)
                                                                       have q997 := @Cash.Proof.cLeaf ℝ q8 q782 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                                                       have q998 := Cash.Proof.both _ _ _ _ _ _ _ q996 q997 (@Cash.Proof.azr ℝ q8 q994)
                                                                       have q999 := @Cash.Proof.cLeaf ℝ q8 q693 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                                                       have q1000 := @Cash.Proof.right1 ℝ _ q846 (Cash.Proof.leaf ⟨512, 0, 0⟩ q693) q715 Cash.Proof.z q846 q999 (@Cash.Proof.azr ℝ q8 q846)
                                                                       have q1001 := Cash.Proof.right1 _ _ _ _ _ q1000 (@Cash.Proof.aj ℝ q8 q826 q846)
                                                                       let q1002 := Cash.Proof.node q826 q846
                                                                       have q1003 := Cash.Proof.right0 _ _ _ _ _ q1001 (@Cash.Proof.aj ℝ q8 q1002 q974)
                                                                       have q1004 := Cash.Proof.both _ _ _ _ _ _ _ q998 q1003 (@Cash.Proof.aj ℝ _ q994 _)
                                                                       let q1005 := Cash.Proof.node q807 q905
                                                                       have q1006 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q807 q905) (@Cash.Proof.aj ℝ q8 q800 q1005)
                                                                       let q1007 := Cash.Proof.node q800 q1005
                                                                       have q1008 := Cash.Proof.left1 _ _ _ _ _ q1006 (@Cash.Proof.aj ℝ q8 q688 q1007)
                                                                       let q1009 := Cash.Proof.node q688 q1007
                                                                       let q1010 := Cash.Proof.node q994 (Cash.Proof.node q1002 q974)
                                                                       have q1011 := Cash.Proof.both _ _ _ _ _ _ _ q1008 q1004 (@Cash.Proof.aj ℝ q8 q1009 q1010)
                                                                       let q1012 := Cash.Proof.node q955 q656
                                                                       have q1013 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q656 q955) (@Cash.Proof.aj ℝ q8 q1012 q728)
                                                                       have q1014 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 112754822400, 17856⟩)
                                                                         (⟨0, 112754804543, 17856⟩) rfl
                                                                       have q1015 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 112754804543, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q942
                                                                       let q1016 := Cash.Proof.node q1012 q728
                                                                       let q1017 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 112754804543, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q942
                                                                       have q1018 := Cash.Proof.both _ _ _ _ _ _ _ q1013 (Cash.Proof.right0 _ _ _ _ _ q1014 q1015) (@Cash.Proof.aj ℝ q8 q1016 q1017)
                                                                       have q1019 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1009 q1010) (Cash.Proof.node q1016 q1017)
                                                                       have q1021 := @Cash.Proof.cLeaf ℝ q8 q484 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                       have q1022 := @Cash.Proof.left1 ℝ _ q479 q499 q688 Cash.Proof.z q479 q1021 (@Cash.Proof.azr ℝ q8 q479)
                                                                       let q1023 := Cash.Proof.node q315 q479
                                                                       have q1024 := @Cash.Proof.left1 ℝ _ q315 q639 q688 q479 q1023 q1022 (@Cash.Proof.aj ℝ q8 q315 q479)
                                                                       have q1025 := @Cash.Proof.cLeaf ℝ q8 q558 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                                                       have q1026 := @Cash.Proof.aLeaf ℝ q8 q236 (⟨9632, 0, 0⟩) (⟨0, 9664, 0⟩) (⟨0, 32, 0⟩) rfl
                                                                       have q1027 := Cash.Proof.right0 _ _ _ _ _ q1026 (@Cash.Proof.aj ℝ _ _ q905)
                                                                       let q1028 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 32, 0⟩ q236) q905
                                                                       have q1029 := Cash.Proof.both _ _ _ _ _ _ _ q1025 q1027 (@Cash.Proof.azl ℝ q8 q1028)
                                                                       have q1030 := Cash.Proof.both _ _ _ _ _ _ _ q1024 q1029 (@Cash.Proof.aj ℝ q8 q1023 q1028)
                                                                       have q1031 := @Cash.Proof.aj ℝ q8 q643 (Cash.Proof.node q1023 q1028)
                                                                       have q1032 := @Cash.Proof.cLeaf ℝ q8 q486 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                       have q1033 := @Cash.Proof.right1 ℝ _ q826 q846 q502 Cash.Proof.z q826 q1032 (@Cash.Proof.azr ℝ q8 q826)
                                                                       have q1034 := @Cash.Proof.cLeaf ℝ q8 q518 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                                                       have q1035 := Cash.Proof.both _ _ _ _ _ _ _ q1034 q597 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1036 := @Cash.Proof.right0 ℝ _ q972 q959 q624 Cash.Proof.z q959 q1035 (@Cash.Proof.azl ℝ q8 q959)
                                                                       have q1037 := @Cash.Proof.both ℝ _ q502 q624 q1002 q974 q826 q959 (Cash.Proof.node q826 q959) q1033 q1036 (@Cash.Proof.aj ℝ q8 q826 q959)
                                                                       have q1038 := @Cash.Proof.aj ℝ q8 q994 (Cash.Proof.node q826 q959)
                                                                       have q1039 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1030 q1031) (Cash.Proof.right1 _ _ _ _ _ q1037 q1038) (@Cash.Proof.aj ℝ _ _ _)
                                                                       let q1040 := Cash.Proof.node q728 q586
                                                                       have q1041 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q586 q728) (@Cash.Proof.aj ℝ q8 q1040 q630)
                                                                       let q1042 := Cash.Proof.node q1040 q630
                                                                       have q1043 := Cash.Proof.right1 _ _ _ _ _ q1041 (@Cash.Proof.aj ℝ q8 q1012 q1042)
                                                                       have q1044 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 7815567480043163874, 17856⟩)
                                                                         (⟨0, 112754804543, 17856⟩) (⟨0, 7815567592797968417, 17856⟩) rfl
                                                                       let q1045 := Cash.Proof.node q942 q565
                                                                       have q1046 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 7815567592797968417, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1045
                                                                       have q1047 := Cash.Proof.both _ _ _ _ _ _ _ q1044 (@Cash.Proof.ajs ℝ q8 q565 q942) q1046
                                                                       have q1048 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1012 q1042) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 7815567592797968417, 17856⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                         (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1045)
                                                                       have q1049 := Cash.Proof.both _ _ _ _ _ _ _ q1039 (Cash.Proof.both _ _ _ _ _ _ _ q1043 q1047 q1048) (@Cash.Proof.aj ℝ _ _ _)
                                                                       let q1052 := Cash.Proof.pre (Cash.L.Lg q137) 1 Cash.Proof.eps
                                                                       let q1053 := Cash.Proof.node (Cash.Proof.node q243 q747) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1052)
                                                                       have q1054 := @Cash.Proof.cLeaf ℝ q8 q746 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q1055 := Cash.Proof.both _ _ _ _ _ _ _ q237 q1054 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       let q1056 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1052
                                                                       have q1057 := Cash.Proof.left0 _ _ _ _ _ q1055 (@Cash.Proof.azl ℝ q8 q1056)
                                                                       have q1058 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q139) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q142)
                                                                         (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q137) q67 (@Cash.Proof.ajs ℝ q8 q747 q243) q1057
                                                                       have q1059 := @Cash.L.weaken ℝ _ q137 1 3 rfl (Cash.L.refute _ _ q252)
                                                                       have q1061 := fun (q1051 : Cash.L.D q1053 3) => Cash.L.orClash _ _ _ _ q1058 q1059 (@Cash.L.negD ℝ _ q1053 _ 3 (@Cash.Proof.both ℝ _ _ _ _ q1056 _ _ _
                                                                         (@Cash.Proof.both ℝ _ q243 q747 q244 _ _ _ _ q241 q750 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q1052 _ _ (@Eq.refl Bool true))
                                                                         (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q1051)
                                                                       have q1062 := @Cash.L.unpackD ℝ q8 q1053 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1061)
                                                                       have q1063 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q8 q1052) rfl
                                                                       have q1064 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q236) rfl
                                                                       have q1065 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q746) rfl
                                                                       have q1066 := Cash.Proof.mulL _ _ _ _ _ _ q1064 q1065 (@Cash.Proof.aj ℝ _ _ _)
                                                                       let q1067 := Cash.Proof.leaf ⟨32, 0, 0⟩ q236
                                                                       let q1068 := Cash.Proof.leaf ⟨32, 0, 0⟩ q746
                                                                       have q1069 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1067 q1068) (Cash.Proof.leaf ⟨0, 32, 0⟩ q1052)
                                                                       have q1070 := Cash.Proof.heqMul _ _ _ q1062 (Cash.Proof.mulL _ _ _ _ _ _ q1066 q1063 q1069)
                                                                       have q1071 := @Cash.Proof.aLeaf ℝ q8 q461 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1072 := @Cash.Proof.cLeaf ℝ q8 q461 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1073 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q945)
                                                                       have q1074 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q335) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q333) q403 q1071
                                                                         (Cash.Proof.left0 _ _ _ _ _ q1072 q1073)
                                                                       have q1075 := @Cash.Proof.cLeaf ℝ q8 q945 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q1076 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q461) (Cash.Proof.leaf ⟨1, 0, 0⟩ q945) (Cash.Proof.leaf ⟨2, 0, 0⟩ q461) (Cash.Proof.leaf
                                                                         ⟨0, 1, 0⟩ q945) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1072 q1075 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1077 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q461) rfl
                                                                       have q1078 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q945) rfl
                                                                       let q1079 := Cash.Proof.leaf ⟨0, 1, 1⟩ q945
                                                                       have q1080 := Cash.Proof.mulL _ _ _ _ _ _ q1077 q1078 (@Cash.Proof.aj ℝ q8 q462 q1079)
                                                                       have q1081 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1080 (Cash.L.negD _ _ 4 q1076 (Cash.L.packD _ _ q1074))
                                                                       have q1082 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q462 q1079) Cash.Proof.Kind.eq q1081
                                                                       have q1083 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q8 q461) rfl
                                                                       have q1084 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q945) rfl
                                                                       let q1085 := Cash.Proof.leaf ⟨0, 16, 0⟩ q461
                                                                       let q1086 := Cash.Proof.leaf ⟨8, 0, 0⟩ q945
                                                                       have q1087 := Cash.Proof.mulL _ _ _ _ _ _ q1083 q1084 (@Cash.Proof.aj ℝ q8 q1085 q1086)
                                                                       have q1088 := Cash.Proof.hadd _ _ _ _ _ q1070 (Cash.Proof.heqMul _ _ _ q1082 q1087) (@Cash.Proof.both ℝ _ _ _ q1085 q1086 _ _ _
                                                                         (@Cash.Proof.left0 ℝ _ q1067 q1068 q1085 _ _ (@Cash.Proof.ajs ℝ _ q1067 q1085) (@Cash.Proof.aj ℝ _ _ q1068)) (@Cash.Proof.aj ℝ _ _ q1086) (@Cash.Proof.aj ℝ _ _ _))
                                                                       have q1089 := @Cash.Proof.aLeaf ℝ q8 q1052 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1090 := @Cash.Proof.cLeaf ℝ q8 q1052 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1091 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q718)
                                                                       have q1092 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q137) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q135) q70 q1089
                                                                         (Cash.Proof.left0 _ _ _ _ _ q1090 q1091)
                                                                       have q1093 := @Cash.Proof.cLeaf ℝ q8 q718 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q1094 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1052) (Cash.Proof.leaf ⟨1, 0, 0⟩ q718) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1052) (Cash.Proof.leaf
                                                                         ⟨0, 1, 0⟩ q718) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1090 q1093 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1095 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1052) rfl
                                                                       have q1096 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q718) rfl
                                                                       let q1097 := Cash.Proof.leaf ⟨0, 1, 1⟩ q718
                                                                       have q1098 := Cash.Proof.mulL _ _ _ _ _ _ q1095 q1096 (@Cash.Proof.aj ℝ q8 q1056 q1097)
                                                                       have q1099 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1098 (Cash.L.negD _ _ 4 q1094 (Cash.L.packD _ _ q1092))
                                                                       have q1100 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q1056 q1097) Cash.Proof.Kind.eq q1099
                                                                       have q1101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1052) rfl
                                                                       have q1102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q8 q718) rfl
                                                                       let q1103 := Cash.Proof.leaf ⟨32, 0, 0⟩ q1052
                                                                       let q1104 := Cash.Proof.leaf ⟨0, 16, 0⟩ q718
                                                                       have q1105 := Cash.Proof.mulL _ _ _ _ _ _ q1101 q1102 (@Cash.Proof.aj ℝ q8 q1103 q1104)
                                                                       let q1106 := Cash.Proof.pre (Cash.L.Lg q148) 1 Cash.Proof.eps
                                                                       have q1107 := @Cash.Proof.aLeaf ℝ q8 q1106 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1108 := @Cash.Proof.cLeaf ℝ q8 q1106 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1109 := @Cash.Proof.left1 ℝ _ q239 (Cash.Proof.leaf ⟨0, 2, 0⟩ q1106) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1106) Cash.Proof.z q239 q1108 (@Cash.Proof.azr ℝ q8 q239)
                                                                       have q1110 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q148) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q146) q221 q1107 q1109
                                                                       have q1111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9900, 0, 0⟩) (⟨9900, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q238) rfl
                                                                       have q1112 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨9900, 0, 0⟩) (⟨0, 19800, 0⟩) (@Cash.Proof.epsR ℝ q8 q1106) (@Eq.refl Bool true)
                                                                       let q1113 := Cash.Proof.leaf ⟨9900, 0, 0⟩ q238
                                                                       let q1114 := Cash.Proof.leaf ⟨0, 19800, 0⟩ q1106
                                                                       have q1115 := Cash.Proof.mulL _ _ _ _ _ _ q1111 q1112 (@Cash.Proof.aj ℝ q8 q1113 q1114)
                                                                       have q1116 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1110)) q1115
                                                                       have q1117 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1100 q1105) q1116 (@Cash.Proof.right0 ℝ _ q1113 q1114 _ _ _
                                                                         (@Cash.Proof.left1 ℝ _ q1103 q1104 q1113 _ _ (@Cash.Proof.aj ℝ _ q1104 q1113) (@Cash.Proof.aj ℝ _ q1103 _)) (@Cash.Proof.aj ℝ _ _ q1114))
                                                                       have q1118 := @Cash.Proof.aLeaf ℝ q8 q296 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1119 := @Cash.Proof.cLeaf ℝ q8 q296 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1120 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q568)
                                                                       have q1121 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q290) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q339) q391 q1118
                                                                         (Cash.Proof.left0 _ _ _ _ _ q1119 q1120)
                                                                       have q1122 := @Cash.Proof.cLeaf ℝ q8 q568 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q1123 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q296) (Cash.Proof.leaf ⟨1, 0, 0⟩ q568) (Cash.Proof.leaf ⟨2, 0, 0⟩ q296) (Cash.Proof.leaf
                                                                         ⟨0, 1, 0⟩ q568) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1119 q1122 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1124 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q296) rfl
                                                                       have q1125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q568) rfl
                                                                       let q1126 := Cash.Proof.leaf ⟨0, 1, 1⟩ q568
                                                                       have q1127 := Cash.Proof.mulL _ _ _ _ _ _ q1124 q1125 (@Cash.Proof.aj ℝ q8 q297 q1126)
                                                                       have q1128 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1127 (Cash.L.negD _ _ 4 q1123 (Cash.L.packD _ _ q1121))
                                                                       have q1129 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q297 q1126) Cash.Proof.Kind.eq q1128
                                                                       have q1130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q8 q296) rfl
                                                                       have q1131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q568) rfl
                                                                       let q1132 := Cash.Proof.leaf ⟨0, 64, 0⟩ q296
                                                                       let q1133 := Cash.Proof.leaf ⟨32, 0, 0⟩ q568
                                                                       have q1134 := Cash.Proof.mulL _ _ _ _ _ _ q1130 q1131 (@Cash.Proof.aj ℝ q8 q1132 q1133)
                                                                       let q1135 := Cash.Proof.pre (Cash.L.Lg q329) 1 Cash.Proof.eps
                                                                       have q1136 := @Cash.Proof.aLeaf ℝ q8 q1135 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1137 := @Cash.Proof.cLeaf ℝ q8 q1135 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       let q1138 := Cash.Proof.leaf ⟨0, 2, 0⟩ q1135
                                                                       let q1139 := Cash.Proof.leaf ⟨2, 0, 0⟩ q1135
                                                                       have q1140 := @Cash.Proof.left1 ℝ _ q438 q1138 q1139 Cash.Proof.z q438 q1137 (@Cash.Proof.azr ℝ q8 q438)
                                                                       have q1141 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q329) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q323) q415 q1136 q1140
                                                                       have q1142 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1129 q1134) (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1141)) (@Cash.Proof.left1 ℝ _ q1132 q1133 _ _ _
                                                                         (@Cash.Proof.right0 ℝ _ q438 q1138 q1133 _ _ (@Cash.Proof.aj ℝ _ q1133 q438) (@Cash.Proof.aj ℝ _ _ q1138)) (@Cash.Proof.aj ℝ _ q1132 _))
                                                                       let q1143 := Cash.Proof.pre (Cash.L.Lg q154) 1 Cash.Proof.eps
                                                                       have q1144 := @Cash.Proof.aLeaf ℝ q8 q1143 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1145 := @Cash.Proof.cLeaf ℝ q8 q1143 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1146 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q306)
                                                                       have q1147 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q154) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q152) q209 q1144
                                                                         (Cash.Proof.left1 _ _ _ _ _ q1145 q1146)
                                                                       have q1148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨79200, 0, 0⟩) (⟨79200, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q306) rfl
                                                                       have q1149 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨79200, 0, 0⟩) (⟨0, 158400, 0⟩) (@Cash.Proof.epsR ℝ q8 q1143) (@Eq.refl Bool true)
                                                                       let q1150 := Cash.Proof.leaf ⟨79200, 0, 0⟩ q306
                                                                       let q1151 := Cash.Proof.leaf ⟨0, 158400, 0⟩ q1143
                                                                       have q1152 := Cash.Proof.mulL _ _ _ _ _ _ q1148 q1149 (@Cash.Proof.aj ℝ q8 q1150 q1151)
                                                                       have q1153 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1147)) q1152
                                                                       have q1154 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1142 q1153 (@Cash.Proof.left1 ℝ _ q1132 _ _ _ _ (@Cash.Proof.both ℝ _ _ q1138 q1150 q1151 _ _ _
                                                                         (@Cash.Proof.aj ℝ _ _ q1150) (@Cash.Proof.ajs ℝ _ q1138 q1151) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q1132 _))
                                                                       let q1155 := Cash.Proof.node q1104 q1113
                                                                       let q1156 := Cash.Proof.node (Cash.Proof.node q1133 q438) q1150
                                                                       let q1157 := Cash.Proof.node q1155 q1156
                                                                       have q1158 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1155 q1156) (@Cash.Proof.aj ℝ q8 q1103 q1157)
                                                                       let q1159 := Cash.Proof.node q1114 q1151
                                                                       have q1160 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1114 q1151) (@Cash.Proof.aj ℝ q8 q1159 q1138)
                                                                       let q1161 := Cash.Proof.node q1103 q1157
                                                                       let q1162 := Cash.Proof.node q1159 q1138
                                                                       have q1163 := Cash.Proof.both _ _ _ _ _ _ _ q1158 q1160 (@Cash.Proof.aj ℝ q8 q1161 q1162)
                                                                       have q1164 := @Cash.Proof.aj ℝ q8 q1132 (Cash.Proof.node q1161 q1162)
                                                                       have q1165 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1117 q1154 (Cash.Proof.right1 _ _ _ _ _ q1163 q1164)
                                                                       have q1166 := @Cash.Proof.cLeaf ℝ q8 q1052 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                       have q1167 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 32, 0⟩ q1052) q1086 q1103 Cash.Proof.z q1086 q1166 (@Cash.Proof.azl ℝ q8 q1086)
                                                                       have q1168 := Cash.Proof.right0 _ _ _ _ _ q1167 (@Cash.Proof.aj ℝ q8 q1086 q1157)
                                                                       let q1169 := Cash.Proof.node q1086 q1157
                                                                       have q1170 := Cash.Proof.right0 _ _ _ _ _ q1168 (@Cash.Proof.aj ℝ q8 q1169 q1162)
                                                                       let q1171 := Cash.Proof.node q1085 q1067
                                                                       let q1172 := Cash.Proof.node q1132 q1171
                                                                       have q1173 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1171 q1132) (@Cash.Proof.aj ℝ q8 q1172 q1068)
                                                                       have q1174 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1172 q1068) (Cash.Proof.node q1169 q1162)
                                                                       have q1175 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1088 q1165 (Cash.Proof.both _ _ _ _ _ _ _ q1173 q1170 q1174)
                                                                       have q1176 := @Cash.Proof.aLeaf ℝ q8 q309 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1177 := @Cash.Proof.cLeaf ℝ q8 q309 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1178 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1106)
                                                                       have q1179 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q150) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q148) q217 q1176
                                                                         (Cash.Proof.left0 _ _ _ _ _ q1177 q1178)
                                                                       have q1180 := @Cash.Proof.cLeaf ℝ q8 q1106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q1181 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q309) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1106) (Cash.Proof.leaf ⟨2, 0, 0⟩ q309) (Cash.Proof.leaf
                                                                         ⟨0, 1, 0⟩ q1106) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1177 q1180 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1182 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q309) rfl
                                                                       have q1183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1106) rfl
                                                                       let q1184 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1106
                                                                       have q1185 := Cash.Proof.mulL _ _ _ _ _ _ q1182 q1183 (@Cash.Proof.aj ℝ q8 q310 q1184)
                                                                       have q1186 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1185 (Cash.L.negD _ _ 4 q1181 (Cash.L.packD _ _ q1179))
                                                                       have q1187 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q310 q1184) Cash.Proof.Kind.eq q1186
                                                                       have q1188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 39600, 0⟩) (⟨0, 39600, 0⟩) (@Cash.Proof.epsR ℝ q8 q309) rfl
                                                                       have q1189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 39600, 0⟩) (⟨19800, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1106) rfl
                                                                       let q1190 := Cash.Proof.leaf ⟨0, 39600, 0⟩ q309
                                                                       let q1191 := Cash.Proof.leaf ⟨19800, 0, 0⟩ q1106
                                                                       have q1192 := Cash.Proof.mulL _ _ _ _ _ _ q1188 q1189 (@Cash.Proof.aj ℝ q8 q1190 q1191)
                                                                       have q1193 := @Cash.Proof.aLeaf ℝ q8 q197 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1194 := @Cash.Proof.cLeaf ℝ q8 q197 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1195 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1143)
                                                                       have q1196 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q157) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q154) q205 q1193
                                                                         (Cash.Proof.left0 _ _ _ _ _ q1194 q1195)
                                                                       have q1197 := @Cash.Proof.cLeaf ℝ q8 q1143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q1198 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q197) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1143) (Cash.Proof.leaf ⟨2, 0, 0⟩ q197) (Cash.Proof.leaf
                                                                         ⟨0, 1, 0⟩ q1143) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1194 q1197 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1199 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q197) rfl
                                                                       have q1200 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1143) rfl
                                                                       let q1201 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1143
                                                                       have q1202 := Cash.Proof.mulL _ _ _ _ _ _ q1199 q1200 (@Cash.Proof.aj ℝ q8 q198 q1201)
                                                                       have q1203 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1202 (Cash.L.negD _ _ 4 q1198 (Cash.L.packD _ _ q1196))
                                                                       have q1204 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q198 q1201) Cash.Proof.Kind.eq q1203
                                                                       have q1205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 316800, 0⟩) (⟨0, 316800, 0⟩) (@Cash.Proof.epsR ℝ q8 q197) rfl
                                                                       have q1206 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 316800, 0⟩) (⟨158400, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1143) rfl
                                                                       let q1207 := Cash.Proof.leaf ⟨0, 316800, 0⟩ q197
                                                                       let q1208 := Cash.Proof.leaf ⟨158400, 0, 0⟩ q1143
                                                                       have q1209 := Cash.Proof.mulL _ _ _ _ _ _ q1205 q1206 (@Cash.Proof.aj ℝ q8 q1207 q1208)
                                                                       have q1210 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
                                                                       have q1211 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                       have q1212 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q1213 := Cash.L.log2Lower _ _ q160 (Cash.Proof.left0 _ _ _ _ _ q1211 q1212)
                                                                       have q1214 := Cash.Proof.both _ _ _ _ _ _ _ q1211 q662 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1215 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                       have q1216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q280 rfl
                                                                       have q1217 := Cash.Proof.mulL _ _ _ _ _ _ q1215 q1216 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q1218 := Cash.L.posScaleD _ _ _ 2 q1210 q1217 (Cash.L.negD _ _ 1 q1214 (Cash.L.packD _ _ q1213))
                                                                       have q1219 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                         (⟨50000000, 0, 34657358⟩) rfl
                                                                       have q1220 := Cash.Proof.both _ _ _ _ _ _ _ q187 q1219 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1221 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                         (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q1220 q1218)
                                                                       have q1222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨270866931852365005898630703, 0, 892849999999⟩) (⟨0, 270866931852365005898630703, 892849999999⟩)
                                                                         (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                                                       have q1223 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨270866931852365005898630703, 0, 892849999999⟩) (⟨7815567592797968417, 0, 17856⟩) q280 rfl
                                                                       have q1224 := Cash.Proof.mulL _ _ _ _ _ _ q1222 q1223 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q1225 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q1204 q1209) (Cash.Proof.hmul _ _ _ _ _ q1221 q285 q1224)
                                                                         (@Cash.Proof.both ℝ _ q1207 q1208 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q1207 _) (@Cash.Proof.aj ℝ _ q1208 _) (@Cash.Proof.aj ℝ _ _ _))
                                                                       have q1226 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q1187 q1192) q1225 (@Cash.Proof.both ℝ _ q1190 q1191 _ _ _ _ _
                                                                         (@Cash.Proof.right0 ℝ _ _ q1207 q1190 _ _ (@Cash.Proof.ajs ℝ _ q1190 _) (@Cash.Proof.aj ℝ _ _ q1207)) (@Cash.Proof.aj ℝ _ q1191 _) (@Cash.Proof.aj ℝ _ _ _))
                                                                       have q1227 := @Cash.Proof.aLeaf ℝ q8 q948 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1228 := @Cash.Proof.cLeaf ℝ q8 q948 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1229 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1135)
                                                                       have q1230 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q331) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q329) q411 q1227
                                                                         (Cash.Proof.left0 _ _ _ _ _ q1228 q1229)
                                                                       have q1231 := @Cash.Proof.cLeaf ℝ q8 q1135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q1232 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q948) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1135) (Cash.Proof.leaf ⟨2, 0, 0⟩ q948) (Cash.Proof.leaf
                                                                         ⟨0, 1, 0⟩ q1135) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1228 q1231 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1233 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q948) rfl
                                                                       have q1234 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q1135) (@Eq.refl Bool true)
                                                                       let q1235 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1135
                                                                       have q1236 := Cash.Proof.mulL _ _ _ _ _ _ q1233 q1234 (@Cash.Proof.aj ℝ q8 q949 q1235)
                                                                       have q1237 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1236 (Cash.L.negD _ _ 4 q1232 (Cash.L.packD _ _ q1230))
                                                                       have q1238 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q949 q1235) Cash.Proof.Kind.eq q1237
                                                                       have q1239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q8 q948) rfl
                                                                       have q1240 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q1135) rfl
                                                                       let q1241 := Cash.Proof.leaf ⟨0, 4, 0⟩ q948
                                                                       have q1242 := Cash.Proof.mulL _ _ _ _ _ _ q1239 q1240 (@Cash.Proof.aj ℝ q8 q1241 q1139)
                                                                       have q1243 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q1226 (Cash.Proof.heqMul _ _ _ q1238 q1242) (@Cash.Proof.both ℝ _ _ _ q1241 q1139 _ _ _
                                                                         (@Cash.Proof.left1 ℝ _ _ q1207 q1241 _ _ (@Cash.Proof.aj ℝ _ q1207 q1241) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q1139) (@Cash.Proof.aj ℝ _ _ _))
                                                                       let q1245 := Cash.Proof.node (Cash.Proof.node q905 q941) q20
                                                                       have q1247 := @Cash.Proof.cLeaf ℝ q8 q904 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q1248 := @Cash.Proof.both ℝ _ q905 q941 q911 q936 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1247 q933 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1249 := @Cash.Proof.both ℝ _ (Cash.Proof.node q905 q941) q20 (Cash.Proof.node q911 q936) q112 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1248 q111
                                                                         (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1253 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q19) (@Eq.refl Bool true)
                                                                       have q1254 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q904) (@Eq.refl Bool true)
                                                                       have q1255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q932) (@Eq.refl Bool true)
                                                                       have q1256 := @Cash.Proof.mulL ℝ _ q905 q941 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q911 q936 (Cash.Proof.node q911 q936) q1254 q1255 (@Cash.Proof.aj ℝ q8 q911 q936)
                                                                       have q1257 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q911 q936) q112
                                                                       have q1259 := @Cash.Proof.aLeaf ℝ q8 q674 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1260 := Cash.L.linkGiven _ _ _ q83 (@Cash.Proof.normAtom ℝ q8 q927)
                                                                       have q1261 := @Cash.Proof.cLeaf ℝ q8 q674 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       let q1262 := Cash.Proof.leaf ⟨2, 0, 0⟩ q674
                                                                       have q1263 := @Cash.Proof.left0 ℝ _ q689 q942 q1262 Cash.Proof.z q942 q1261 (@Cash.Proof.azl ℝ q8 q942)
                                                                       have q1264 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q127) q1260 q82 q1259 q1263
                                                                       have q1265 := Cash.Proof.both _ _ _ _ _ _ _ q1261 q929 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1266 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q674) rfl
                                                                       have q1267 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q928) rfl
                                                                       have q1268 := Cash.Proof.mulL _ _ _ _ _ _ q1266 q1267 (@Cash.Proof.aj ℝ _ q675 _)
                                                                       have q1269 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1268 (Cash.L.negD _ _ 4 q1265 (Cash.L.packD _ _ q1264))
                                                                       have q1270 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q675 (Cash.Proof.leaf ⟨0, 1, 1⟩ q928)) Cash.Proof.Kind.eq q1269
                                                                       have q1271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q674) rfl
                                                                       have q1272 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q928) rfl
                                                                       have q1273 := Cash.Proof.mulL _ _ _ _ _ _ q1271 q1272 (@Cash.Proof.aj ℝ q8 q1262 q935)
                                                                       have q1275 := @Cash.Proof.aLeaf ℝ q8 q746 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1276 := @Cash.Proof.cLeaf ℝ q8 q746 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                       have q1277 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q555)
                                                                       have q1278 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q139) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q355) q357 q1275
                                                                         (Cash.Proof.left0 _ _ _ _ _ q1276 q1277)
                                                                       have q1279 := @Cash.Proof.cLeaf ℝ q8 q555 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q1280 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q746) (Cash.Proof.leaf ⟨1, 0, 0⟩ q555) (Cash.Proof.leaf ⟨2, 0, 0⟩ q746) (Cash.Proof.leaf
                                                                         ⟨0, 1, 0⟩ q555) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1276 q1279 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1281 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q746) rfl
                                                                       have q1282 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q8 q555) rfl
                                                                       let q1283 := Cash.Proof.leaf ⟨0, 1, 1⟩ q555
                                                                       have q1284 := Cash.Proof.mulL _ _ _ _ _ _ q1281 q1282 (@Cash.Proof.aj ℝ q8 q747 q1283)
                                                                       have q1285 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) q1284 (Cash.L.negD _ _ 4 q1280 (Cash.L.packD _ _ q1278))
                                                                       have q1286 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q747 q1283) Cash.Proof.Kind.eq q1285
                                                                       have q1287 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q8 q746) rfl
                                                                       have q1288 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4096, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q555) rfl
                                                                       let q1289 := Cash.Proof.leaf ⟨0, 4096, 0⟩ q746
                                                                       let q1290 := Cash.Proof.leaf ⟨2048, 0, 0⟩ q555
                                                                       have q1291 := Cash.Proof.mulL _ _ _ _ _ _ q1287 q1288 (@Cash.Proof.aj ℝ q8 q1289 q1290)
                                                                       let q1292 := Cash.Proof.node q1262 q1289
                                                                       have q1293 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1262 q1289) (@Cash.Proof.aj ℝ q8 q1292 q936)
                                                                       let q1294 := Cash.Proof.node q1292 q936
                                                                       have q1295 := Cash.Proof.left1 _ _ _ _ _ q1293 (@Cash.Proof.aj ℝ q8 q911 q1294)
                                                                       let q1296 := Cash.Proof.node q112 q935
                                                                       let q1297 := Cash.Proof.node q1296 q1290
                                                                       have q1298 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q911 q1294) q1297
                                                                       have q1299 := Cash.Proof.both _ _ _ _ _ _ _ q1295 (@Cash.Proof.aj ℝ q8 q1296 q1290) q1298
                                                                       let q1301 := Cash.Proof.node q1190 q911
                                                                       have q1302 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 270866931852365005898630703, 892849999999⟩ Cash.Proof.eps) q1301
                                                                       have q1303 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q8 q1190 q911) q1302
                                                                       let q1304 := Cash.Proof.node q936 q1241
                                                                       have q1305 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1241 q936) (@Cash.Proof.aj ℝ q8 q1207 q1304)
                                                                       let q1306 := Cash.Proof.node q1207 q1304
                                                                       have q1307 := Cash.Proof.right1 _ _ _ _ _ q1305 (@Cash.Proof.aj ℝ q8 q1292 q1306)
                                                                       let q1308 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 270866931852365005898630703, 892849999999⟩ Cash.Proof.eps) q1301
                                                                       let q1309 := Cash.Proof.node q1292 q1306
                                                                       have q1310 := Cash.Proof.both _ _ _ _ _ _ _ q1303 q1307 (@Cash.Proof.aj ℝ q8 q1308 q1309)
                                                                       let q1311 := Cash.Proof.node (Cash.Proof.node q1191 (Cash.Proof.node q1208 (Cash.Proof.leaf ⟨7815567592797968417, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) q1139
                                                                       have q1312 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1308 q1309) (Cash.Proof.node q1311 q1297)
                                                                       have q1313 := Cash.Proof.both _ _ _ _ _ _ _ q1310 (@Cash.Proof.aj ℝ q8 q1311 q1297) q1312
                                                                       have q1315 := @Cash.Proof.ajs ℝ q8 q1132 (Cash.Proof.leaf ⟨0, 270866931852365005898630703, 892849999999⟩ Cash.Proof.eps)
                                                                       let q1316 := Cash.Proof.node q1190 q1085
                                                                       let q1317 := Cash.Proof.node q1067 q911
                                                                       have q1318 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q8 q1085 q1190) (@Cash.Proof.aj ℝ q8 q1067 q911) (@Cash.Proof.aj ℝ q8 q1316 q1317)
                                                                       let q1319 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 270866931852365005898630703, 892849999999⟩ Cash.Proof.eps) q1132
                                                                       let q1320 := Cash.Proof.node q1316 q1317
                                                                       have q1321 := Cash.Proof.both _ _ _ _ _ _ _ q1315 q1318 (@Cash.Proof.aj ℝ q8 q1319 q1320)
                                                                       have q1322 := @Cash.Proof.aLeaf ℝ q8 q746 (⟨32, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4064, 0⟩) rfl
                                                                       let q1323 := Cash.Proof.leaf ⟨0, 4064, 0⟩ q746
                                                                       have q1324 := Cash.Proof.right1 _ _ _ _ _ q1322 (@Cash.Proof.aj ℝ q8 q1262 q1323)
                                                                       let q1325 := Cash.Proof.node q1262 q1323
                                                                       have q1326 := Cash.Proof.right0 _ _ _ _ _ q1324 (@Cash.Proof.aj ℝ q8 q1325 q1306)
                                                                       have q1327 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q1319 q1320) (Cash.Proof.node q1325 q1306)
                                                                       have q1328 := @Cash.Proof.cLeaf ℝ q8 q1106 (⟨0, 19800, 0⟩) (⟨19800, 0, 0⟩) rfl
                                                                       have q1329 := @Cash.Proof.cLeaf ℝ q8 q1143 (⟨0, 158400, 0⟩) (⟨158400, 0, 0⟩) rfl
                                                                       have q1330 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨7815567592797968417, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q1331 := Cash.Proof.both _ _ _ _ _ _ _ q1328 (Cash.Proof.right0 _ _ _ _ _ q1329 q1330) q1330
                                                                       have q1332 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨7815567592797968417, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q1333 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨7815567592797968417, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1297
                                                                       have q1334 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1331 q1137 q1332) q1333
                                                                       have q1335 := @Cash.Proof.aj ℝ q8 q1169 (Cash.Proof.node (Cash.Proof.leaf ⟨7815567592797968417, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1297)
                                                                       have q1336 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1321 q1326 q1327) (Cash.Proof.left1 _ _ _ _ _ q1334 q1335) (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q1338 := @Cash.Proof.cLeaf ℝ q8 q309 (⟨39600, 0, 0⟩) (⟨0, 39600, 0⟩) rfl
                                                                       have q1339 := @Cash.Proof.cLeaf ℝ q8 q461 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                                                       have q1340 := @Cash.Proof.both ℝ _ q315 q479 q1190 q1085 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1338 q1339 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1341 := @Cash.Proof.cLeaf ℝ q8 q236 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                       have q1342 := Cash.Proof.both _ _ _ _ _ _ _ q1341 q1247 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1343 := Cash.Proof.both _ _ _ _ _ _ _ q1340 q1342 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1344 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨270866931852365005898630703, 0, 892849999999⟩) (⟨0, 270866931852365005898630703, 892849999999⟩) rfl
                                                                       have q1345 := @Cash.Proof.cLeaf ℝ q8 q296 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                                                       have q1346 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨270866931852365005898630703, 0, 892849999999⟩ Cash.Proof.eps) q302 (Cash.Proof.leaf
                                                                         ⟨0, 270866931852365005898630703, 892849999999⟩ Cash.Proof.eps) q1132 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1344 q1345 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1347 := Cash.Proof.both _ _ _ _ _ _ _ q1346 q1343 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1348 := @Cash.Proof.cLeaf ℝ q8 q746 (⟨4064, 0, 0⟩) (⟨0, 4064, 0⟩) rfl
                                                                       have q1349 := Cash.Proof.both _ _ _ _ _ _ _ q1261 q1348 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1350 := @Cash.Proof.cLeaf ℝ q8 q197 (⟨316800, 0, 0⟩) (⟨0, 316800, 0⟩) rfl
                                                                       have q1351 := @Cash.Proof.cLeaf ℝ q8 q948 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                       have q1352 := @Cash.Proof.both ℝ _ q941 q954 q936 q1241 Cash.Proof.z Cash.Proof.z Cash.Proof.z q933 q1351 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1353 := @Cash.Proof.both ℝ _ q826 q959 q1207 q1304 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1350 q1352 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1354 := @Cash.Proof.both ℝ _ q994 (Cash.Proof.node q826 q959) q1325 q1306 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1349 q1353 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1355 := Cash.Proof.both _ _ _ _ _ _ _ q1347 q1354 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1356 := @Cash.Proof.cLeaf ℝ q8 q945 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                       have q1357 := @Cash.Proof.left0 ℝ _ q955 q656 q1086 Cash.Proof.z q656 q1356 (@Cash.Proof.azl ℝ q8 q656)
                                                                       have q1358 := @Cash.Proof.cLeaf ℝ q8 q718 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                                                       have q1359 := @Cash.Proof.cLeaf ℝ q8 q238 (⟨0, 9900, 0⟩) (⟨9900, 0, 0⟩) rfl
                                                                       have q1360 := @Cash.Proof.both ℝ _ q728 q586 q1104 q1113 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1358 q1359 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1361 := @Cash.Proof.cLeaf ℝ q8 q568 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                       have q1362 := @Cash.Proof.both ℝ _ q576 q325 q1133 q438 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1361 q442 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1363 := @Cash.Proof.cLeaf ℝ q8 q306 (⟨0, 79200, 0⟩) (⟨79200, 0, 0⟩) rfl
                                                                       have q1364 := @Cash.Proof.both ℝ _ q628 q316 (Cash.Proof.node q1133 q438) q1150 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1362 q1363 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1365 := Cash.Proof.both _ _ _ _ _ _ _ q1360 q1364 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1366 := @Cash.Proof.both ℝ _ q1012 q1042 q1086 q1157 q656 Cash.Proof.z q656 q1357 q1365 (@Cash.Proof.azr ℝ q8 q656)
                                                                       have q1367 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 7815567592797968417, 17856⟩)
                                                                         (⟨7815567592797968417, 0, 17856⟩) rfl
                                                                       have q1368 := @Cash.Proof.right1 ℝ _ q112 q935 q942 Cash.Proof.z q112 q929 (@Cash.Proof.azr ℝ q8 q112)
                                                                       have q1369 := @Cash.Proof.cLeaf ℝ q8 q555 (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) rfl
                                                                       have q1370 := @Cash.Proof.both ℝ _ q942 q565 q1296 q1290 q112 Cash.Proof.z q112 q1368 q1369 (@Cash.Proof.azr ℝ q8 q112)
                                                                       have q1371 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 7815567592797968417, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1045 (Cash.Proof.leaf ⟨7815567592797968417, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1297 Cash.Proof.z q112 q112 q1367 q1370 (@Cash.Proof.azl ℝ q8 q112)
                                                                       have q1372 := Cash.Proof.both _ _ _ _ _ _ _ q1366 q1371 (@Cash.Proof.aj ℝ q8 q656 q112)
                                                                       have q1373 := Cash.Proof.both _ _ _ _ _ _ _ q1355 q1372 (@Cash.Proof.azl ℝ _ _)
                                                                       have q1375 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q1376 := Cash.Proof.both _ _ _ _ _ _ _ q1375 q111 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                                       have q1378 := fun (q1 : ¬2 * (Shape.vol a / q4) ≤ Shape.vol a / q6) => have q101 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q100 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                         have q105 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q102 q103 q104) (Cash.L.packD _ _ q101) :);
                                                                         have q108 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q107 q105 :); have q115 := (fun (q46 : Cash.L.D q47 6) =>
                                                                         have q49 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q48 q46 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                         (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q18) q110 q113 _ _ _ _ q49 (Cash.L.refute _ _ q93) q108
                                                                         (@Cash.L.topD ℝ q8 q21) (@Eq.refl Bool true) :) :); have q117 := (fun (q25 : Cash.L.D q26 6) => Cash.L.Product.conflict _ _ _ q28 _ _ _ q25 (Cash.L.refute _ _ q45)
                                                                         (Cash.L.refute _ _ q115) rfl :); have q270 := (fun (q22 : Cash.L.D q18 6) => Cash.L.Product.conflict _ _ _ q24 _ _ _ (Cash.L.refute _ _ q117)
                                                                         (Cash.L.refute _ _ q268) q22 rfl :); have q273 := (fun (q7 : Cash.L.D q21 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12)
                                                                         (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q18) q110 q113 _ _ _ _ q271 (Cash.L.refute _ _ q270) q108 q7 (@Eq.refl Bool true) :);
                                                                         have q274 := (@Cash.L.unpackD ℝ q8 q21 Cash.Proof.Kind.gt (Cash.L.refute _ _ q273) :); have q658 := (@Cash.L.weaken ℝ _ q47 1 3 rfl (Cash.L.refute _ _ q115) :);
                                                                         have q659 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q48 q658 :); have q670 := (fun (q653 : Cash.L.D q657 3) =>
                                                                         Cash.L.orClash _ _ _ _ q668 q659 (Cash.L.negD _ _ _ q664 q653) :); have q671 := (@Cash.L.unpackD ℝ q8 q657 Cash.Proof.Kind.eq (Cash.L.refute _ _ q670) :);
                                                                         have q780 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q671 q770 (Cash.Proof.both _ _ _ _ _ _ _ q774 q777 q779) :);
                                                                         have q817 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q780 q805 (Cash.Proof.left0 _ _ _ _ _ q815 q816) :); have q915 := (fun (q903 : Cash.L.D q907 3) =>
                                                                         Cash.L.orClash _ _ _ _ q913 q658 (@Cash.L.negD ℝ _ q907 _ 3 (@Cash.Proof.both ℝ _ q905 _ q911 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q904 _ _ (@Eq.refl Bool true))
                                                                         (@Cash.Proof.both ℝ _ q906 q598 q655 q594 _ _ _ q666 q592 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) q903) :);
                                                                         have q916 := (@Cash.L.unpackD ℝ q8 q907 Cash.Proof.Kind.eq (Cash.L.refute _ _ q915) :); have q926 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q902 q916
                                                                         (Cash.Proof.left0 _ _ _ _ _ q924 q925) :); have q968 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q926 q958
                                                                         (Cash.Proof.both _ _ _ _ _ _ _ q963 q966 q967) :); have q989 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q871 q968
                                                                         (Cash.Proof.both _ _ _ _ _ _ _ q983 q987 q988) :); have q1020 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q817 q989
                                                                         (Cash.Proof.both _ _ _ _ _ _ _ q1011 q1018 q1019) :); have q1050 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q652 q1020 q1049 :);
                                                                         have q1246 := (@Cash.L.weaken ℝ _ q18 1 3 rfl (Cash.L.refute _ _ q270) :); have q1251 := (fun (q1244 : Cash.L.D q1245 3) => Cash.L.orClash _ _ _ _
                                                                         (@Cash.L.prodLinked ℝ _ _ q26 q55 q18 q905 q941 q112 _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q26) (@Cash.L.linkGiven ℝ _ _ _ q55 q941
                                                                         (@Cash.Proof.invOther ℝ _ q6 q6 _ q55 q83 q83 (@Cash.Proof.normAtom ℝ q8 q15)) (@Cash.Proof.normAtom ℝ q8 q931)) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q18) q24
                                                                         (@Cash.Proof.aj ℝ _ q905 q941) (@Cash.Proof.left0 ℝ _ _ q112 _ _ q112 (@Cash.Proof.both ℝ _ q911 q936 q905 q941 _ _ _ q909 q939 (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
                                                                         (@Cash.Proof.azl ℝ _ q112))) q1246 (Cash.L.negD _ _ _ q1249 q1244) :); have q1252 := (@Cash.L.unpackD ℝ q8 q1245 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1251) :);
                                                                         have q1258 := (Cash.Proof.heqMul _ _ _ q1252 (Cash.Proof.mulL _ _ _ _ _ _ q1256 q1253 q1257) :); have q1274 := (Cash.Proof.hadd _ _ _ _ _ q1258
                                                                         (Cash.Proof.heqMul _ _ _ q1270 q1273) (@Cash.Proof.both ℝ _ _ q112 q1262 q935 _ _ _ (@Cash.Proof.left1 ℝ _ q911 q936 q1262 _ _ (@Cash.Proof.ajs ℝ _ q936 q1262)
                                                                         (@Cash.Proof.aj ℝ _ q911 _)) (@Cash.Proof.aj ℝ _ q112 q935) (@Cash.Proof.aj ℝ _ _ _)) :); have q1300 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1274
                                                                         (Cash.Proof.heqMul _ _ _ q1286 q1291) q1299 :); have q1314 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q1243 q1300 q1313 :);
                                                                         have q1337 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1175 q1314 q1336 :);
                                                                         have q1374 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1050 q1337 q1373 :);
                                                                         have q1377 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q274 q1374 q1376 :); (Cash.Proof.hfalse q1377 :)
                                                                       exact Classical.byContradiction q1378))
  linarith only [a0,a1,b]
