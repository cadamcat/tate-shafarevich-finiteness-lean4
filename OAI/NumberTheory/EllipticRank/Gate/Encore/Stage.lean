-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Gate.Encore.Soloist
public import OAI.NumberTheory.EllipticRank.Gate.Song.Response
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Poster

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

open Arrow Housing

namespace Chorus
variable {q} {p : t.Price r} {F : t.Frame r} (k : q.Chorus p F)

variable {s : Finset (t.lab r).Root} (d : Disjoint F.τ.roots s)

abbrev hall : t.Frame r :=
  ⟨_,_,good_wings F.good d⟩

abbrev band : (hall d).Band :=
  ⟨horn t r,left_Lw k.live⟩

/-- Issue as track on enlarged frame. -/
abbrev sing (a) (x : q.roleSeat a) (m : x.root ∈ s) : (hall d).Duet :=
  ⟨q.part a x,q.issue_typed (.mark a) x,q.part_live k.live a x m⟩

include k

lemma solo (a) (x : q.roleSeat a) (fresh : x.root ∉ F.τ.roots)
    {A : Type} (f : (t.Pair r).Label → A) :
    (t.lyr r p).ent (.single _ a) f = Hw F.τ F.deck {x.root} (f ∘ q.part a x) := by
  let c := Ctx.single (Names t r) a
  let z : q.Casts c := ⟨fun _ => x,fun _ _ _ => rfl⟩
  have : Finite (q.cast.cues (marks c)).I := inferInstanceAs (Finite Unit)
  have e : z.roots = {x.root} := by
    ext; rw [Batch.mem_iff]
    rw [Finset.mem_singleton]
    exact ⟨fun ⟨_,h⟩ => h.symm,fun h => ⟨(),h.symm⟩⟩
  rw [← e]
  have len : c.size ≤ t.I.M^5 := by
    change Fintype.card Unit ≤ _
    rw [Fintype.card_unit]
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := t.I
     let qq3 := qq2.M ^ 5
     let qq5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let qq6 : ℝ := Nat.cast qq2.M
     let qq10 : ℝ := Nat.cast qq2.G
     let qq18 := qq2.L
     have qq24 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have qq25 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq26 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have qq27 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
       (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq24 (@Cash.Proof.hpos ℝ qq5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq25 qq26
     have qq28 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq29 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
     have qq30 := Cash.L.assemble _ _ _ _ _ _ qq27 qq27 (@Cash.Proof.hpos ℝ qq5 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨8, 0, 0⟩) rfl) qq28 qq29
     have qq31 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
     have qq32 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq33 := Cash.L.assemble _ _ _ _ _ _ qq30 qq31 (@Cash.Proof.hpos ℝ qq5 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨15625, 0, 0⟩) rfl) qq32 (@Cash.Proof.ajs ℝ _ _ _)
     have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq35 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 0⟩) rfl)
     have qq36 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq5 (⟨1000000, 0, 0⟩) rfl) qq34 qq35
     have qq37 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have qq38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq5 1000000) qq37
     have qq39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq18) qq38 (@Cash.Proof.ajs ℝ _ _ _)
     have qq40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq39 (And.left (Dial.pay t.toDial))
     have qq41 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have qq42 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq18 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq43 := Cash.Proof.both _ _ _ _ _ _ _ qq41 qq42 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq44 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq45 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre qq18 1 Cash.Proof.eps)
     have qq46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) qq45 (@Eq.refl Bool true)
     have qq47 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ (Cash.Proof.pre qq18 1 Cash.Proof.eps))
     have qq48 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq44 qq46 qq47) (Cash.L.negD _ _ 5 qq43 (Cash.L.packD _ _ qq40))
     have qq49 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq50 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq18 1 Cash.Proof.eps) (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have qq51 := Cash.Proof.both _ _ _ _ _ _ _ qq49 qq50 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
     have qq53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq45 rfl
     have qq54 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 1 Cash.Proof.eps))
     have qq55 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq5 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq52 qq53 qq54) (Cash.L.negD _ _ _ qq51 qq48)
     have qq56 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq57 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
     have qq58 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq59 := Cash.Proof.both _ _ _ _ _ _ _ qq57 qq58 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq60 := Cash.Proof.both _ _ _ _ _ _ _ qq56 qq59 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq61 := @Cash.L.topD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre
       (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 1 Cash.Proof.eps))) 1 Cash.Proof.eps))))
     have qq63 := fun (qq23 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) qq33 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
       (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
       (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 qq23 qq36 qq55 (Cash.L.negD _ _ _ qq60 qq61) rfl
     have qq65 := fun (qq22 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq18 _ _ _ 1 1
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq63) (Cash.L.refute _ _ qq63) qq22 rfl
     have qq67 := fun (qq21 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq18 _ _ _ 2 2
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq65) (Cash.L.refute _ _ qq65) qq21 rfl
     have qq69 := fun (qq20 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq18 _ _ _ 4 4
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq67) (Cash.L.refute _ _ qq67) qq20 rfl
     have qq71 := fun (qq19 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq18 _ _ _ 8 8
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq69) (Cash.L.refute _ _ qq69) qq19 rfl
     have qq73 := fun (qq17 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 32 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq18 _ _ _ 16 16
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq71) (Cash.L.refute _ _ qq71) qq17 rfl
     have qq74 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq5 qq18)
     have qq75 := Cash.Proof.preB qq18 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq75 rfl
     have qq77 := Cash.Proof.preB qq18 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq77 rfl
     have qq79 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq74 qq76) qq78
     have qq80 := Cash.Proof.preB qq18 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq80 rfl
     have qq82 := Cash.Proof.preB qq18 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq82 rfl
     have qq84 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq79 qq81) qq83
     have qq85 := Cash.Proof.preB qq18 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq85 rfl
     have qq87 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq18 32 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq88 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ qq84 qq86) qq87
     have qq89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq10) qq88 (@Cash.Proof.ajs ℝ _ _ _)
     have qq90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq89 (And.left (And.right (Dial.pay t.toDial)))
     have qq91 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq18 32 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq92 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq10 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq93 := Cash.Proof.both _ _ _ _ _ _ _ qq91 qq92 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq94 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq10 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq95 := Cash.Proof.both _ _ _ _ _ _ _ qq87 qq94 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq96 := Cash.L.negD _ _ 6 qq95 (Cash.L.negD _ _ 5 qq93 (Cash.L.packD _ _ qq90))
     have qq97 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 1 Cash.Proof.eps))
     have qq98 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 32 Cash.Proof.eps))
     have qq99 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 1 Cash.Proof.eps))
     have qq100 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 32 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq101 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
     have qq102 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 32 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq103 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq104 := Cash.Proof.both _ _ _ _ _ _ _ qq102 qq103 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq105 := @Cash.L.topD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq18 32 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
       (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
     have qq107 := fun (qq16 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq97 qq98 (Cash.Proof.left0 _ _ _ _ _ qq91 qq99)
       (Cash.Proof.left0 _ _ _ _ _ qq100 qq101) _ _ 5 7 qq16 (Cash.L.refute _ _ qq73) qq96 (Cash.L.negD _ _ _ qq104 qq105) (@Eq.refl Bool true)
     have qq109 := fun (qq15 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq10 _ _ _ 1 1
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq107) (Cash.L.refute _ _ qq107) qq15 rfl
     have qq111 := fun (qq14 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq10 _ _ _ 2 2
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq109) (Cash.L.refute _ _ qq109) qq14 rfl
     have qq113 := fun (qq13 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq10 _ _ _ 4 4
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq111) (Cash.L.refute _ _ qq111) qq13 rfl
     have qq115 := fun (qq12 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq10 _ _ _ 8 8
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq113) (Cash.L.refute _ _ qq113) qq12 rfl
     have qq117 := fun (qq11 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 32 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq10 _ _ _ 16 16
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq115) (Cash.L.refute _ _ qq115) qq11 rfl
     have qq119 := fun (qq9 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 64 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq10 _ _ _ 32 32
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq117) (Cash.L.refute _ _ qq117) qq9 rfl
     have qq120 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq5 qq10)
     have qq121 := Cash.Proof.preB qq10 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq121 rfl
     have qq123 := Cash.Proof.preB qq10 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq123 rfl
     have qq125 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq120 qq122) qq124
     have qq126 := Cash.Proof.preB qq10 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq126 rfl
     have qq128 := Cash.Proof.preB qq10 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq128 rfl
     have qq130 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq125 qq127) qq129
     have qq131 := Cash.Proof.preB qq10 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq131 rfl
     have qq133 := Cash.Proof.preB qq10 _ _ _ 32 32 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq133 rfl
     have qq135 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq130 qq132) qq134
     have qq136 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq10 64 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq137 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq6) (Cash.Proof.normNeg _ _ _ qq135 qq136) (@Cash.Proof.ajs ℝ _ _ _)
     have qq138 := And.left (And.right (And.right (Dial.pay t.toDial)))
     have qq139 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq137 qq138
     have qq140 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq10 64 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq141 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq6 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq142 := Cash.Proof.both _ _ _ _ _ _ _ qq140 qq141 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq143 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 64 Cash.Proof.eps))
     have qq144 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq6 1 Cash.Proof.eps))
     have qq145 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq6 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq146 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 64 Cash.Proof.eps))
     have qq147 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq6 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq148 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 64 Cash.Proof.eps))) 1 Cash.Proof.eps))
     have qq149 := @Cash.L.topD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 64 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
       (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq6 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
     have qq151 := fun (qq8 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq6 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq143 qq144 (Cash.Proof.left1 _ _ _ _ _ qq145 qq146)
       (Cash.Proof.left1 _ _ _ _ _ qq147 qq148) _ _ 6 _ (Cash.L.refute _ _ qq119) qq8 (Cash.L.negD _ _ 5 qq142 (Cash.L.packD _ _ qq139)) qq149 (@Eq.refl Bool true)
     have qq153 := fun (qq7 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq6 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq6 _ _ _ 1 1
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq151) (Cash.L.refute _ _ qq151) qq7 rfl
     have qq155 := fun (qq4 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq6 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq6 _ _ _ 2 2
       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq153) (Cash.L.refute _ _ qq153) qq4 rfl
     have qq157 := Cash.Proof.preB qq6 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq157 rfl
     have qq159 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq6 _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ _ _)
     have qq160 := Cash.Proof.preB qq6 _ _ _ 4 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq160 rfl
     have qq163 := fun (qq156 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq6 5 Cash.Proof.eps)) 2) => Cash.L.Product.conflict _ _ _ qq161 5 5 _ (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq158)) (Cash.L.packD _ _ qq159) qq156
       (@Eq.refl Bool true)
     have qq164 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq5 qq6)
     have qq165 := Cash.Proof.preB qq6 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
     have qq166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq165 rfl
     have qq167 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq164 qq166) qq158
     have qq168 := Cash.Proof.powSucc _ _ _ _ _ qq167 (@Cash.Proof.normAtom ℝ qq5 qq6) qq161
     have qq169 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (Eq.trans (@Cash.Rules.castNatPow ℝ _ _ _) qq168) (@Cash.Proof.normOne ℝ qq5) (@Cash.Proof.ajs ℝ _ _ _)
     have qq170 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq6 5 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq171 := Cash.Proof.both _ _ _ _ _ _ _ qq49 qq170 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
     have qq172 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast qq3) Cash.Proof.eps) _ _ qq169 qq171
     have qq173 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 1) qq172 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ qq49 (@Cash.Proof.azl ℝ _ _))
     have qq176 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre qq6 5 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq179 := fun (qq1 : ¬1 ≤ qq3) => have qq174 := (@Cash.Proof.sendGap ℝ qq5 ℕ (Cash.embeddingNat ℝ) qq3 1 rfl (Cash.Proof.negLE _ _ _ qq1) :); have qq175 := (Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ qq173 qq174) :);
       have qq177 := (Cash.L.intersect _ _ 6 (Cash.L.refute _ _ qq163) (Cash.L.negD _ _ 5 qq176 qq175) :);
       (Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ _ _ _ _ 4 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq155) (Cash.L.refute _ _ qq151) qq177 rfl :)
     exact Classical.byContradiction qq179)
  exact k.ent c len z (by rw [e];simpa) f

lemma rate (a) (x : q.roleSeat a) (m : x.root ∈ s) :
    (k.sing d a x m).H = (t.lyr r p).rate a :=
  (Hw_subset F.good d (Finset.singleton_subset_iff.mpr m)
      (q.part_live k.live a x (Finset.mem_singleton_self _))).trans
    (k.solo a x (Finset.disjoint_right.mp d m) id).symm

lemma sealed [WAPI] (est : Estate t.kit)
    (u) (x : q.roleSeat (.mask (some u))) (m : x.root ∈ s) :
    Seal (t.item u) (k.sing d _ x m) :=
  (q.m.set u).seal est x (k.sing d _ x m).live

variable {a : t.stock.Table}

lemma sing_graph (ha : Gate t.stock a) (x : q.roleSeat (.gate a)) (m : x.root ∈ s) :
    k.sing d _ x m = (k.band d).graph a (k.sing d _ x m).fst := by
  calc
    _ = (k.band d).graph (fix a) (k.sing d _ x m).fst := rfl
    _ = _ := by rw [fix,if_pos ha]

set_option maxHeartbeats 4000000 in
lemma graph (ha : Gate t.stock a) : IsGraph (t.lyr r p) t.s (.gate a) := by
  obtain ⟨x,fresh⟩ := Pile.Seat.fresh (t.sourcePile r) F.τ.roots
  have d' : Disjoint F.τ.roots {x.root} := by simpa
  have m : x.root ∈ ({x.root} : Finset _) := Finset.mem_singleton_self _
  constructor
  · rw [← k.rate d' (.gate a) x m,k.sing_graph d' ha x m]
    exact ((k.band d').graph_cap ha _).trans (add_le_add (Track.cap _) (by (set_option backward.isDefEq.respectTransparency false in
                                                                            let qq2 := t.toDial
                                                                            let qq3 := qq2.s
                                                                            let qq5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                            let qq6 := qq2.I
                                                                            let qq7 := Inv.Scale.H qq6
                                                                            let qq8 := Cash.Proof.pre qq7 10000 Cash.Proof.eps
                                                                            let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                                                            let qq10 := Cash.Proof.pre (Cash.L.Lg qq9) 1 Cash.Proof.eps
                                                                            let qq11 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                                                                            let qq12 := qq3⁻¹
                                                                            let qq13 := Cash.Proof.pre (Real.log qq12) 1 Cash.Proof.eps
                                                                            let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
                                                                            let qq17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps)
                                                                            let qq19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 2500 Cash.Proof.eps)
                                                                            let qq21 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 1250 Cash.Proof.eps)
                                                                            let qq23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 625 Cash.Proof.eps)
                                                                            let qq25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 624 Cash.Proof.eps)
                                                                            let qq27 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 312 Cash.Proof.eps)
                                                                            let qq29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps)
                                                                            let qq31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 78 Cash.Proof.eps)
                                                                            let qq33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 39 Cash.Proof.eps)
                                                                            let qq35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 38 Cash.Proof.eps)
                                                                            let qq37 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 19 Cash.Proof.eps)
                                                                            let qq39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 18 Cash.Proof.eps)
                                                                            let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 9 Cash.Proof.eps)
                                                                            let qq43 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 8 Cash.Proof.eps)
                                                                            let qq45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 4 Cash.Proof.eps)
                                                                            let qq47 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 2 Cash.Proof.eps)
                                                                            let qq49 := Cash.Proof.pre qq7 1 Cash.Proof.eps
                                                                            let qq50 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq49
                                                                            let qq52 : ℝ := Cash.Proof.pre (Nat.cast qq2.n) 1 Cash.Proof.eps
                                                                            let qq53 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq52
                                                                            let qq55 : ℝ := Nat.cast qq2.N
                                                                            let qq56 := Cash.Proof.pre qq55 10000 Cash.Proof.eps
                                                                            let qq57 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq56
                                                                            let qq59 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 5000 Cash.Proof.eps)
                                                                            let qq61 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 2500 Cash.Proof.eps)
                                                                            let qq63 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 1250 Cash.Proof.eps)
                                                                            let qq65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 625 Cash.Proof.eps)
                                                                            let qq67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 624 Cash.Proof.eps)
                                                                            let qq69 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 312 Cash.Proof.eps)
                                                                            let qq71 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 156 Cash.Proof.eps)
                                                                            let qq73 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 78 Cash.Proof.eps)
                                                                            let qq75 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 39 Cash.Proof.eps)
                                                                            let qq77 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 38 Cash.Proof.eps)
                                                                            let qq79 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 19 Cash.Proof.eps)
                                                                            let qq81 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 18 Cash.Proof.eps)
                                                                            let qq83 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 9 Cash.Proof.eps)
                                                                            let qq85 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 8 Cash.Proof.eps)
                                                                            let qq87 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 4 Cash.Proof.eps)
                                                                            let qq89 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 2 Cash.Proof.eps)
                                                                            let qq91 := Cash.Proof.pre qq55 1 Cash.Proof.eps
                                                                            let qq92 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq91
                                                                            let qq94 : ℝ := Nat.cast qq6.G
                                                                            let qq95 := Cash.Proof.pre qq94 10000 Cash.Proof.eps
                                                                            let qq96 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq95
                                                                            let qq98 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 5000 Cash.Proof.eps)
                                                                            let qq100 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 2500 Cash.Proof.eps)
                                                                            let qq102 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 1250 Cash.Proof.eps)
                                                                            let qq104 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 625 Cash.Proof.eps)
                                                                            let qq106 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 624 Cash.Proof.eps)
                                                                            let qq108 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 312 Cash.Proof.eps)
                                                                            let qq110 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 156 Cash.Proof.eps)
                                                                            let qq112 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 78 Cash.Proof.eps)
                                                                            let qq114 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 39 Cash.Proof.eps)
                                                                            let qq116 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 38 Cash.Proof.eps)
                                                                            let qq118 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 19 Cash.Proof.eps)
                                                                            let qq120 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 18 Cash.Proof.eps)
                                                                            let qq122 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 9 Cash.Proof.eps)
                                                                            let qq124 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 8 Cash.Proof.eps)
                                                                            let qq126 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 4 Cash.Proof.eps)
                                                                            let qq128 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq94 2 Cash.Proof.eps)
                                                                            let qq130 := Cash.Proof.pre qq94 1 Cash.Proof.eps
                                                                            let qq131 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq130
                                                                            have qq132 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq131
                                                                            let qq134 := qq6.L
                                                                            let qq135 := Cash.Proof.pre qq134 32 Cash.Proof.eps
                                                                            let qq136 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq135
                                                                            let qq138 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq134 16 Cash.Proof.eps)
                                                                            let qq140 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq134 8 Cash.Proof.eps)
                                                                            let qq142 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq134 4 Cash.Proof.eps)
                                                                            let qq144 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq134 2 Cash.Proof.eps)
                                                                            let qq146 := Cash.Proof.pre qq134 1 Cash.Proof.eps
                                                                            let qq147 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq146
                                                                            have qq148 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq147
                                                                            have qq149 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                            have qq150 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq151 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                              (⟨3, 0, 0⟩) rfl
                                                                            have qq152 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl)
                                                                              (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq149 (@Cash.Proof.hpos ℝ qq5
                                                                              (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) qq150 qq151
                                                                            have qq153 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq154 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩)
                                                                              (⟨6, 0, 0⟩) rfl
                                                                            have qq155 := Cash.L.assemble _ _ _ _ _ _ qq152 qq152 (@Cash.Proof.hpos ℝ qq5 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨8, 0, 0⟩) rfl) qq153 qq154
                                                                            have qq156 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                                            have qq157 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq158 := Cash.L.assemble _ _ _ _ _ _ qq155 qq156 (@Cash.Proof.hpos ℝ qq5 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨15625, 0, 0⟩) rfl) qq157
                                                                              (@Cash.Proof.ajs ℝ _ _ _)
                                                                            have qq159 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                            have qq160 := Cash.Proof.left0 _ _ _ _ _ qq159 (@Cash.Proof.azl ℝ qq5 qq147)
                                                                            have qq161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq162 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 0⟩) rfl)
                                                                            have qq163 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq5 (⟨1000000, 0, 0⟩) rfl) qq161 qq162
                                                                            have qq164 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                                            have qq165 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq5 1000000) qq164
                                                                            have qq166 := @Cash.Proof.ajs ℝ qq5 qq147 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                                            have qq167 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq134) qq165 qq166
                                                                            have qq168 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq167 (And.left (Dial.pay qq2))
                                                                            have qq169 := @Cash.Proof.cLeaf ℝ qq5 qq146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq170 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq147 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq146) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq159 qq169 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq171 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq5 qq146) (@Eq.refl Bool true)
                                                                            have qq173 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq146)
                                                                            have qq174 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq171 qq172 qq173) (Cash.L.negD _ _ 5 qq170
                                                                              (Cash.L.packD _ _ qq168))
                                                                            have qq175 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq176 := @Cash.Proof.cLeaf ℝ qq5 qq146 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                            have qq177 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq146) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                              (Cash.Proof.leaf ⟨1, 0, 999999⟩ qq146) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq175 qq176 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq178 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq146) rfl
                                                                            have qq180 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq147
                                                                            have qq181 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ qq146) (Cash.Proof.leaf
                                                                              ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq147 (Cash.Proof.node (Cash.Proof.leaf
                                                                              ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq147) qq178 qq179 qq180
                                                                            have qq182 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq5 (⟨1000000, 0, 0⟩) rfl) qq181 (Cash.L.negD _ _ _ qq177 qq174)
                                                                            have qq183 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                            have qq184 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq185 := Cash.Proof.pre (Cash.L.Lg qq147) 1 Cash.Proof.eps
                                                                            let qq186 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq185
                                                                            have qq187 := Cash.Proof.left1 _ _ _ _ _ qq184 (@Cash.Proof.azr ℝ qq5 qq186)
                                                                            have qq188 := Cash.Proof.both _ _ _ _ _ _ _ qq187 qq183 (@Cash.Proof.azr ℝ qq5 qq186)
                                                                            let qq189 := Cash.Proof.node (Cash.Proof.node qq186 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq191 := fun (qq145 : Cash.L.D qq147 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq148 qq158 qq160 qq188 _ _ _ _ qq145 qq163 qq182 (@Cash.L.topD ℝ qq5 qq189)
                                                                              (@Eq.refl Bool true)
                                                                            have qq193 := fun (qq143 : Cash.L.D qq144 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq134 _ _ _ 1 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq191) (Cash.L.refute _ _ qq191) qq143 rfl
                                                                            have qq195 := fun (qq141 : Cash.L.D qq142 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq134 _ _ _ 2 2
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq193) (Cash.L.refute _ _ qq193) qq141 rfl
                                                                            have qq197 := fun (qq139 : Cash.L.D qq140 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq134 _ _ _ 4 4
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq195) (Cash.L.refute _ _ qq195) qq139 rfl
                                                                            have qq199 := fun (qq137 : Cash.L.D qq138 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq134 _ _ _ 8 8
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq197) (Cash.L.refute _ _ qq197) qq137 rfl
                                                                            have qq201 := fun (qq133 : Cash.L.D qq136 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq135 _ _ _ (@Cash.Proof.preB ℝ _ qq134 _ _ _ 16 16
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq199) (Cash.L.refute _ _ qq199) qq133 rfl
                                                                            have qq202 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq5 qq134)
                                                                            have qq203 := Cash.Proof.preB qq134 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq203 rfl
                                                                            have qq205 := Cash.Proof.preB qq134 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq205 rfl
                                                                            have qq207 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq202 qq204) qq206
                                                                            have qq208 := Cash.Proof.preB qq134 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq208 rfl
                                                                            have qq210 := Cash.Proof.preB qq134 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq210 rfl
                                                                            have qq212 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq207 qq209) qq211
                                                                            have qq213 := Cash.Proof.preB qq134 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq213 rfl
                                                                            have qq215 := @Cash.Proof.cLeaf ℝ qq5 qq135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq216 := @Cash.Proof.normNeg ℝ _ (qq134 ^ 32 :) qq136 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq135) (Cash.Proof.powDouble _ _ _ _ qq212 qq214) qq215
                                                                            have qq217 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq94) qq216 (@Cash.Proof.ajs ℝ _ qq131 _)
                                                                            have qq218 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq217 (And.left (And.right (Dial.pay qq2)))
                                                                            have qq219 := @Cash.Proof.cLeaf ℝ qq5 qq135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq220 := @Cash.Proof.cLeaf ℝ qq5 qq130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq221 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq135) qq131 qq136 (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq130) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq219 qq220 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq222 := @Cash.Proof.cLeaf ℝ qq5 qq130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq223 := @Cash.Proof.both ℝ _ qq136 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq130) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq135) qq131 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq215 qq222 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq224 := Cash.L.negD _ _ 6 qq223 (Cash.L.negD _ _ 5 qq221 (Cash.L.packD _ _ qq218))
                                                                            have qq225 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq136
                                                                            have qq226 := Cash.Proof.left0 _ _ _ _ _ qq219 (@Cash.Proof.azl ℝ qq5 qq131)
                                                                            let qq227 := Cash.Proof.pre (Cash.L.Lg qq136) 1 Cash.Proof.eps
                                                                            have qq228 := @Cash.Proof.cLeaf ℝ qq5 qq227 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq229 := Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps
                                                                            let qq230 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq229
                                                                            have qq231 := Cash.Proof.left0 _ _ _ _ _ qq228 (@Cash.Proof.azl ℝ qq5 qq230)
                                                                            have qq232 := @Cash.Proof.cLeaf ℝ qq5 qq227 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq233 := @Cash.Proof.cLeaf ℝ qq5 qq229 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq234 := Cash.Proof.both _ _ _ _ _ _ _ qq232 qq233 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            let qq235 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq227
                                                                            let qq236 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq229
                                                                            let qq237 := Cash.Proof.node qq235 qq236
                                                                            have qq238 := Cash.L.negD _ _ _ qq234 (@Cash.L.topD ℝ qq5 qq237)
                                                                            have qq240 := fun (qq129 : Cash.L.D qq131 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq132 qq225 qq226 qq231 _ _ 5 7 qq129 (Cash.L.refute _ _ qq201) qq224 qq238
                                                                              (@Eq.refl Bool true)
                                                                            have qq242 := fun (qq127 : Cash.L.D qq128 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 1 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq240) (Cash.L.refute _ _ qq240) qq127 rfl
                                                                            have qq244 := fun (qq125 : Cash.L.D qq126 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 2 2
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq242) (Cash.L.refute _ _ qq242) qq125 rfl
                                                                            have qq246 := fun (qq123 : Cash.L.D qq124 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 4 4
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq244) (Cash.L.refute _ _ qq244) qq123 rfl
                                                                            have qq248 := fun (qq121 : Cash.L.D qq122 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 8 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq246) (Cash.L.refute _ _ qq240) qq121 rfl
                                                                            have qq250 := fun (qq119 : Cash.L.D qq120 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 9 9
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq248) (Cash.L.refute _ _ qq248) qq119 rfl
                                                                            have qq252 := fun (qq117 : Cash.L.D qq118 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 18 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq250) (Cash.L.refute _ _ qq240) qq117 rfl
                                                                            have qq254 := fun (qq115 : Cash.L.D qq116 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 19 19
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq252) (Cash.L.refute _ _ qq252) qq115 rfl
                                                                            have qq256 := fun (qq113 : Cash.L.D qq114 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 38 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq254) (Cash.L.refute _ _ qq240) qq113 rfl
                                                                            have qq258 := fun (qq111 : Cash.L.D qq112 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 39 39
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq256) (Cash.L.refute _ _ qq256) qq111 rfl
                                                                            have qq260 := fun (qq109 : Cash.L.D qq110 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 78 78
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq258) (Cash.L.refute _ _ qq258) qq109 rfl
                                                                            have qq262 := fun (qq107 : Cash.L.D qq108 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 156 156
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq260) (Cash.L.refute _ _ qq260) qq107 rfl
                                                                            have qq264 := fun (qq105 : Cash.L.D qq106 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 312 312
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq262) (Cash.L.refute _ _ qq262) qq105 rfl
                                                                            have qq266 := fun (qq103 : Cash.L.D qq104 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 624 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq264) (Cash.L.refute _ _ qq240) qq103 rfl
                                                                            have qq268 := fun (qq101 : Cash.L.D qq102 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 625 625
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq266) (Cash.L.refute _ _ qq266) qq101 rfl
                                                                            have qq270 := fun (qq99 : Cash.L.D qq100 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 1250 1250
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq268) (Cash.L.refute _ _ qq268) qq99 rfl
                                                                            have qq272 := fun (qq97 : Cash.L.D qq98 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 2500 2500
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq270) (Cash.L.refute _ _ qq270) qq97 rfl
                                                                            have qq274 := fun (qq93 : Cash.L.D qq96 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq95 _ _ _ (@Cash.Proof.preB ℝ _ qq94 _ _ _ 5000 5000
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq272) (Cash.L.refute _ _ qq272) qq93 rfl
                                                                            have qq275 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq5 qq94)
                                                                            have qq276 := Cash.Proof.preB qq94 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq277 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq276 rfl
                                                                            have qq278 := Cash.Proof.preB qq94 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq279 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq278 rfl
                                                                            have qq280 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq275 qq277) qq279
                                                                            have qq281 := Cash.Proof.preB qq94 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq281 rfl
                                                                            have qq283 := Cash.Proof.preB qq94 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq283 rfl
                                                                            have qq285 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq280 qq282) (@Cash.Proof.normAtom ℝ qq5 qq94) qq284
                                                                            have qq286 := Cash.Proof.preB qq94 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq287 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq286 rfl
                                                                            have qq288 := Cash.Proof.preB qq94 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq289 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq288 rfl
                                                                            have qq290 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq285 qq287) (@Cash.Proof.normAtom ℝ qq5 qq94) qq289
                                                                            have qq291 := Cash.Proof.preB qq94 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq292 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq291 rfl
                                                                            have qq293 := Cash.Proof.preB qq94 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq294 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq293 rfl
                                                                            have qq295 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq290 qq292) (@Cash.Proof.normAtom ℝ qq5 qq94) qq294
                                                                            have qq296 := Cash.Proof.preB qq94 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq297 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq296 rfl
                                                                            have qq298 := Cash.Proof.preB qq94 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq299 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq298 rfl
                                                                            have qq300 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq295 qq297) qq299
                                                                            have qq301 := Cash.Proof.preB qq94 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq301 rfl
                                                                            have qq303 := Cash.Proof.preB qq94 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq303 rfl
                                                                            have qq305 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq300 qq302) qq304
                                                                            have qq306 := Cash.Proof.preB qq94 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq306 rfl
                                                                            have qq308 := Cash.Proof.powSucc _ _ _ _ _ qq305 (@Cash.Proof.normAtom ℝ qq5 qq94) qq307
                                                                            have qq309 := Cash.Proof.preB qq94 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq310 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq309 rfl
                                                                            have qq311 := Cash.Proof.preB qq94 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq312 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq311 rfl
                                                                            have qq313 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq308 qq310) qq312
                                                                            have qq314 := Cash.Proof.preB qq94 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq314 rfl
                                                                            have qq316 := Cash.Proof.preB qq94 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq317 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq316 rfl
                                                                            have qq318 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq313 qq315) qq317
                                                                            have qq319 := @Cash.Proof.cLeaf ℝ qq5 qq95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq320 := @Cash.Proof.normNeg ℝ _ (qq94 ^ 10000 :) qq96 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq95) qq318 qq319
                                                                            have qq321 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq55) qq320 (@Cash.Proof.ajs ℝ _ qq92 _)
                                                                            have qq322 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
                                                                            have qq323 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq321 qq322
                                                                            have qq324 := @Cash.Proof.cLeaf ℝ qq5 qq95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq325 := @Cash.Proof.cLeaf ℝ qq5 qq91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq326 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq95) qq92 qq96 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq91) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq324 qq325
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq327 := @Cash.Proof.cLeaf ℝ qq5 qq91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq328 := @Cash.Proof.both ℝ _ qq96 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq91) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq95) qq92 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq319 qq327
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq329 := Cash.L.negD _ _ 6 qq328 (Cash.L.negD _ _ 5 qq326 (Cash.L.packD _ _ qq323))
                                                                            have qq330 := Cash.Proof.left0 _ _ _ _ _ qq324 (@Cash.Proof.azl ℝ qq5 qq92)
                                                                            let qq331 := Cash.Proof.pre (Cash.L.Lg qq96) 1 Cash.Proof.eps
                                                                            have qq332 := @Cash.Proof.cLeaf ℝ qq5 qq331 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq333 := Cash.Proof.pre (Cash.L.Lg qq92) 1 Cash.Proof.eps
                                                                            let qq334 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq333
                                                                            have qq335 := Cash.Proof.left0 _ _ _ _ _ qq332 (@Cash.Proof.azl ℝ qq5 qq334)
                                                                            have qq336 := @Cash.Proof.cLeaf ℝ qq5 qq331 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq337 := @Cash.Proof.cLeaf ℝ qq5 qq333 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq338 := Cash.Proof.both _ _ _ _ _ _ _ qq336 qq337 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            let qq339 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq331
                                                                            let qq340 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq333
                                                                            let qq341 := Cash.Proof.node qq339 qq340
                                                                            have qq342 := Cash.L.negD _ _ _ qq338 (@Cash.L.topD ℝ qq5 qq341)
                                                                            have qq344 := fun (qq90 : Cash.L.D qq92 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq92)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq96) qq330 qq335 _ _ 5 7 qq90 (Cash.L.refute _ _ qq274) qq329 qq342 (@Eq.refl Bool true)
                                                                            have qq346 := fun (qq88 : Cash.L.D qq89 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 1 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq344) (Cash.L.refute _ _ qq344) qq88 rfl
                                                                            have qq348 := fun (qq86 : Cash.L.D qq87 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 2 2
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq346) (Cash.L.refute _ _ qq346) qq86 rfl
                                                                            have qq350 := fun (qq84 : Cash.L.D qq85 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 4 4
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq348) (Cash.L.refute _ _ qq348) qq84 rfl
                                                                            have qq352 := fun (qq82 : Cash.L.D qq83 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 8 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq350) (Cash.L.refute _ _ qq344) qq82 rfl
                                                                            have qq354 := fun (qq80 : Cash.L.D qq81 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 9 9
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq352) (Cash.L.refute _ _ qq352) qq80 rfl
                                                                            have qq356 := fun (qq78 : Cash.L.D qq79 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 18 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq354) (Cash.L.refute _ _ qq344) qq78 rfl
                                                                            have qq358 := fun (qq76 : Cash.L.D qq77 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 19 19
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq356) (Cash.L.refute _ _ qq356) qq76 rfl
                                                                            have qq360 := fun (qq74 : Cash.L.D qq75 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 38 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq358) (Cash.L.refute _ _ qq344) qq74 rfl
                                                                            have qq362 := fun (qq72 : Cash.L.D qq73 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 39 39
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq360) (Cash.L.refute _ _ qq360) qq72 rfl
                                                                            have qq364 := fun (qq70 : Cash.L.D qq71 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 78 78
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq362) (Cash.L.refute _ _ qq362) qq70 rfl
                                                                            have qq366 := fun (qq68 : Cash.L.D qq69 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 156 156
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq364) (Cash.L.refute _ _ qq364) qq68 rfl
                                                                            have qq368 := fun (qq66 : Cash.L.D qq67 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 312 312
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq366) (Cash.L.refute _ _ qq366) qq66 rfl
                                                                            have qq370 := fun (qq64 : Cash.L.D qq65 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 624 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq368) (Cash.L.refute _ _ qq344) qq64 rfl
                                                                            have qq372 := fun (qq62 : Cash.L.D qq63 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 625 625
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq370) (Cash.L.refute _ _ qq370) qq62 rfl
                                                                            have qq374 := fun (qq60 : Cash.L.D qq61 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 1250 1250
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq372) (Cash.L.refute _ _ qq372) qq60 rfl
                                                                            have qq376 := fun (qq58 : Cash.L.D qq59 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 2500 2500
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq374) (Cash.L.refute _ _ qq374) qq58 rfl
                                                                            have qq378 := fun (qq54 : Cash.L.D qq57 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq56 _ _ _ (@Cash.Proof.preB ℝ _ qq55 _ _ _ 5000 5000
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq376) (Cash.L.refute _ _ qq376) qq54 rfl
                                                                            have qq379 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq5 qq55)
                                                                            have qq380 := Cash.Proof.preB qq55 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq381 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq380 rfl
                                                                            have qq382 := Cash.Proof.preB qq55 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq383 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq382 rfl
                                                                            have qq384 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq379 qq381) qq383
                                                                            have qq385 := Cash.Proof.preB qq55 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq386 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq385 rfl
                                                                            have qq387 := Cash.Proof.preB qq55 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq388 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq387 rfl
                                                                            have qq389 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq384 qq386) (@Cash.Proof.normAtom ℝ qq5 qq55) qq388
                                                                            have qq390 := Cash.Proof.preB qq55 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq391 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq390 rfl
                                                                            have qq392 := Cash.Proof.preB qq55 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq393 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq392 rfl
                                                                            have qq394 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq389 qq391) (@Cash.Proof.normAtom ℝ qq5 qq55) qq393
                                                                            have qq395 := Cash.Proof.preB qq55 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq395 rfl
                                                                            have qq397 := Cash.Proof.preB qq55 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq398 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq397 rfl
                                                                            have qq399 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq394 qq396) (@Cash.Proof.normAtom ℝ qq5 qq55) qq398
                                                                            have qq400 := Cash.Proof.preB qq55 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq401 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq400 rfl
                                                                            have qq402 := Cash.Proof.preB qq55 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq403 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq402 rfl
                                                                            have qq404 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq399 qq401) qq403
                                                                            have qq405 := Cash.Proof.preB qq55 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq406 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq405 rfl
                                                                            have qq407 := Cash.Proof.preB qq55 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq408 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq407 rfl
                                                                            have qq409 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq404 qq406) qq408
                                                                            have qq410 := Cash.Proof.preB qq55 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq411 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq410 rfl
                                                                            have qq412 := Cash.Proof.powSucc _ _ _ _ _ qq409 (@Cash.Proof.normAtom ℝ qq5 qq55) qq411
                                                                            have qq413 := Cash.Proof.preB qq55 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq414 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq413 rfl
                                                                            have qq415 := Cash.Proof.preB qq55 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq416 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq415 rfl
                                                                            have qq417 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq412 qq414) qq416
                                                                            have qq418 := Cash.Proof.preB qq55 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq419 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq418 rfl
                                                                            have qq420 := Cash.Proof.preB qq55 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq421 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq420 rfl
                                                                            have qq422 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq417 qq419) qq421
                                                                            have qq423 := @Cash.Proof.cLeaf ℝ qq5 qq56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq424 := @Cash.Proof.normNeg ℝ _ (qq55 ^ 10000 :) qq57 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq56) qq422 qq423
                                                                            have qq425 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq424 (@Cash.Proof.ajs ℝ _ qq53 _)
                                                                            have qq426 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
                                                                            have qq427 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq425 (And.left qq426)
                                                                            have qq428 := @Cash.Proof.cLeaf ℝ qq5 qq56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq429 := @Cash.Proof.cLeaf ℝ qq5 qq52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq430 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq56) qq53 qq57 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq52) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq428 qq429
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq431 := @Cash.Proof.cLeaf ℝ qq5 qq52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq432 := @Cash.Proof.both ℝ _ qq57 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq52) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq56) qq53 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq423 qq431
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq433 := Cash.L.negD _ _ 6 qq432 (Cash.L.negD _ _ 5 qq430 (Cash.L.packD _ _ qq427))
                                                                            have qq434 := Cash.Proof.left0 _ _ _ _ _ qq428 (@Cash.Proof.azl ℝ qq5 qq53)
                                                                            let qq435 := Cash.Proof.pre (Cash.L.Lg qq57) 1 Cash.Proof.eps
                                                                            have qq436 := @Cash.Proof.cLeaf ℝ qq5 qq435 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq437 := Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps
                                                                            let qq438 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq437
                                                                            have qq439 := Cash.Proof.left1 _ _ _ _ _ qq436 (@Cash.Proof.azr ℝ qq5 qq438)
                                                                            let qq440 := Cash.Proof.node qq438 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq435)
                                                                            have qq442 := fun (qq51 : Cash.L.D qq53 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq53)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq57) qq434 qq439 _ _ 5 _ qq51 (Cash.L.refute _ _ qq378) qq433 (@Cash.L.topD ℝ qq5 qq440) (@Eq.refl Bool true)
                                                                            have qq443 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq7 _ qq50 _ _ (@Cash.Proof.normAtom ℝ _ qq7) (@Cash.Proof.normNeg ℝ _ _ qq53 _
                                                                              (@Cash.Proof.normAtom ℝ _ _) qq429) (@Cash.Proof.ajs ℝ _ qq50 _)) (And.left (And.right qq426))
                                                                            have qq444 := @Cash.Proof.cLeaf ℝ qq5 qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq445 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq52) qq50 qq53 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq431 qq444
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq446 := @Cash.Proof.cLeaf ℝ qq5 qq49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq447 := @Cash.Proof.both ℝ _ qq53 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq52) qq50 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq429 qq446
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq448 := Cash.L.negD _ _ 6 qq447 (Cash.L.negD _ _ 5 qq445 (Cash.L.packD _ _ qq443))
                                                                            have qq449 := Cash.Proof.left0 _ _ _ _ _ qq431 (@Cash.Proof.azl ℝ qq5 qq50)
                                                                            have qq450 := @Cash.Proof.cLeaf ℝ qq5 qq437 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq451 := Cash.Proof.pre (Cash.L.Lg qq50) 1 Cash.Proof.eps
                                                                            let qq452 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq451
                                                                            have qq453 := Cash.Proof.left1 _ _ _ _ _ qq450 (@Cash.Proof.azr ℝ qq5 qq452)
                                                                            let qq454 := Cash.Proof.node qq452 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq437)
                                                                            have qq456 := fun (qq48 : Cash.L.D qq50 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq50)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq53) qq449 qq453 _ _ 5 _ qq48 (Cash.L.refute _ _ qq442) qq448 (@Cash.L.topD ℝ qq5 qq454) (@Eq.refl Bool true)
                                                                            have qq458 := fun (qq46 : Cash.L.D qq47 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 1 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq456) (Cash.L.refute _ _ qq456) qq46 rfl
                                                                            have qq460 := fun (qq44 : Cash.L.D qq45 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 2 2
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq458) (Cash.L.refute _ _ qq458) qq44 rfl
                                                                            have qq462 := fun (qq42 : Cash.L.D qq43 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 4 4
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq460) (Cash.L.refute _ _ qq460) qq42 rfl
                                                                            have qq464 := fun (qq40 : Cash.L.D qq41 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 8 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq462) (Cash.L.refute _ _ qq456) qq40 rfl
                                                                            have qq466 := fun (qq38 : Cash.L.D qq39 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 9 9
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq464) (Cash.L.refute _ _ qq464) qq38 rfl
                                                                            have qq468 := fun (qq36 : Cash.L.D qq37 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 18 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq466) (Cash.L.refute _ _ qq456) qq36 rfl
                                                                            have qq470 := fun (qq34 : Cash.L.D qq35 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 19 19
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq468) (Cash.L.refute _ _ qq468) qq34 rfl
                                                                            have qq472 := fun (qq32 : Cash.L.D qq33 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 38 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq470) (Cash.L.refute _ _ qq456) qq32 rfl
                                                                            have qq474 := fun (qq30 : Cash.L.D qq31 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 39 39
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq472) (Cash.L.refute _ _ qq472) qq30 rfl
                                                                            have qq476 := fun (qq28 : Cash.L.D qq29 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 78 78
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq474) (Cash.L.refute _ _ qq474) qq28 rfl
                                                                            have qq478 := fun (qq26 : Cash.L.D qq27 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 156 156
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq476) (Cash.L.refute _ _ qq476) qq26 rfl
                                                                            have qq480 := fun (qq24 : Cash.L.D qq25 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 312 312
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq478) (Cash.L.refute _ _ qq478) qq24 rfl
                                                                            have qq482 := fun (qq22 : Cash.L.D qq23 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 624 1
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq480) (Cash.L.refute _ _ qq456) qq22 rfl
                                                                            have qq484 := fun (qq20 : Cash.L.D qq21 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 625 625
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq482) (Cash.L.refute _ _ qq482) qq20 rfl
                                                                            have qq486 := fun (qq18 : Cash.L.D qq19 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 1250 1250
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq484) (Cash.L.refute _ _ qq484) qq18 rfl
                                                                            have qq488 := fun (qq16 : Cash.L.D qq17 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 2500 2500
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq486) (Cash.L.refute _ _ qq486) qq16 rfl
                                                                            have qq490 := fun (qq15 : Cash.L.D qq9 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq8 _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 5000 5000
                                                                              (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq488) (Cash.L.refute _ _ qq488) qq15 rfl
                                                                            have qq491 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq5 qq7)
                                                                            have qq492 := Cash.Proof.preB qq7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq493 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq492 rfl
                                                                            have qq494 := Cash.Proof.preB qq7 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq495 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq494 rfl
                                                                            have qq496 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq491 qq493) qq495
                                                                            have qq497 := Cash.Proof.preB qq7 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq498 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq497 rfl
                                                                            have qq499 := Cash.Proof.preB qq7 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq500 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq499 rfl
                                                                            have qq501 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq496 qq498) (@Cash.Proof.normAtom ℝ qq5 qq7) qq500
                                                                            have qq502 := Cash.Proof.preB qq7 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq503 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq502 rfl
                                                                            have qq504 := Cash.Proof.preB qq7 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq505 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq504 rfl
                                                                            have qq506 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq501 qq503) (@Cash.Proof.normAtom ℝ qq5 qq7) qq505
                                                                            have qq507 := Cash.Proof.preB qq7 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq508 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq507 rfl
                                                                            have qq509 := Cash.Proof.preB qq7 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq510 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq509 rfl
                                                                            have qq511 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq506 qq508) (@Cash.Proof.normAtom ℝ qq5 qq7) qq510
                                                                            have qq512 := Cash.Proof.preB qq7 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq513 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq512 rfl
                                                                            have qq514 := Cash.Proof.preB qq7 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq515 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq514 rfl
                                                                            have qq516 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq511 qq513) qq515
                                                                            have qq517 := Cash.Proof.preB qq7 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq518 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq517 rfl
                                                                            have qq519 := Cash.Proof.preB qq7 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq520 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq519 rfl
                                                                            have qq521 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq516 qq518) qq520
                                                                            have qq522 := Cash.Proof.preB qq7 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq523 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq522 rfl
                                                                            have qq524 := Cash.Proof.powSucc _ _ _ _ _ qq521 (@Cash.Proof.normAtom ℝ qq5 qq7) qq523
                                                                            have qq525 := Cash.Proof.preB qq7 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq526 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq525 rfl
                                                                            have qq527 := Cash.Proof.preB qq7 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq528 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq527 rfl
                                                                            have qq529 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq524 qq526) qq528
                                                                            have qq530 := Cash.Proof.preB qq7 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq531 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq530 rfl
                                                                            have qq532 := Cash.Proof.preB qq7 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq533 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq532 rfl
                                                                            have qq534 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq529 qq531) qq533
                                                                            have qq535 := @Cash.Proof.cLeaf ℝ qq5 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq536 := @Cash.Proof.normNeg ℝ _ (qq7 ^ 10000 :) qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8) qq534 qq535
                                                                            let qq537 := Cash.Proof.pre qq12 1 Cash.Proof.eps
                                                                            have qq538 := @Cash.Proof.ajs ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq537) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8)
                                                                            have qq539 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq12) qq536 qq538
                                                                            have qq540 := And.left (And.right (And.right (And.right qq426)))
                                                                            have qq541 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq539 qq540
                                                                            have qq542 := @Cash.Proof.cLeaf ℝ qq5 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq543 := @Cash.Proof.cLeaf ℝ qq5 qq537 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq544 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq537) qq9 (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq537) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq542 qq543 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq546 := fun (qq4 : Cash.L.D (Cash.Proof.node qq11 qq14) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq9)
                                                                              (@Cash.L.linkGiven ℝ _ _ qq12 _ _ (@Cash.Proof.normAtom ℝ _ qq12) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ qq9 _ _ _ qq9
                                                                              (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ qq9)) (@Cash.Proof.left1 ℝ _ qq11 qq14 _ _ qq11 (@Cash.Proof.cLeaf ℝ _ qq13 _ _ rfl)
                                                                              (@Cash.Proof.azr ℝ _ qq11)) _ _ 6 _ (Cash.L.refute _ _ qq490) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 qq544 (Cash.L.packD _ _ qq541)) qq4 rfl
                                                                            have qq547 := @Cash.Proof.cLeaf ℝ qq5 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq548 := @Cash.Proof.cLeaf ℝ qq5 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq549 := Cash.Proof.both _ _ _ _ _ _ _ qq547 qq548 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq550 := Cash.L.negD _ _ _ qq549 (Cash.L.refute _ _ qq546)
                                                                            let qq551 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
                                                                            have qq552 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) qq551) Cash.Proof.Kind.ge qq550
                                                                            have qq553 := @Cash.Proof.hpos ℝ qq5 (⟨100000000, 0, 69314718⟩) rfl
                                                                            have qq554 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq555 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                            have qq556 := Cash.L.log2Upper _ _ qq149 (Cash.Proof.left1 _ _ _ _ _ qq554 qq555)
                                                                            have qq557 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq558 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                            have qq559 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq558 rfl
                                                                            have qq560 := Cash.Proof.mulL _ _ _ _ _ _ qq557 qq559 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq561 := Cash.L.posScaleD _ _ _ 1 qq553 qq560 (Cash.L.packD _ _ qq556)
                                                                            have qq562 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                              (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq561
                                                                            have qq563 := @Cash.Proof.hpos ℝ qq5 (⟨547206009595177582129920000, 0, 17856⟩) rfl
                                                                            have qq564 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨547206009595177582129920000, 0, 17856⟩) (⟨547206009595177582129920000, 0, 17856⟩)
                                                                              (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq565 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨547206009595177582129920000, 0, 17856⟩) (⟨0, 789451385635968000000000000, 17856⟩) qq558 rfl
                                                                            have qq566 := Cash.Proof.mulL _ _ _ _ _ _ qq564 qq565 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq567 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq102
                                                                            have qq568 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq100
                                                                            let qq569 := Cash.Proof.pre (Cash.L.Lg qq102) 1 Cash.Proof.eps
                                                                            have qq570 := @Cash.Proof.aLeaf ℝ qq5 qq569 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq571 := @Cash.Proof.cLeaf ℝ qq5 qq569 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq572 := Cash.Proof.pre (Cash.L.Lg qq100) 1 Cash.Proof.eps
                                                                            let qq573 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq572
                                                                            have qq574 := Cash.Proof.left1 _ _ _ _ _ qq571 (@Cash.Proof.azr ℝ qq5 qq573)
                                                                            have qq575 := Cash.L.sqLinked _ _ _ _ _ _ qq567 qq568 qq312 qq570 qq574
                                                                            have qq576 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨400000000, 0, 0⟩) (⟨400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq572) (@Eq.refl Bool true)
                                                                            have qq577 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨400000000, 0, 0⟩) (⟨0, 800000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq569) (@Eq.refl Bool true)
                                                                            let qq578 := Cash.Proof.leaf ⟨400000000, 0, 0⟩ qq572
                                                                            let qq579 := Cash.Proof.leaf ⟨0, 800000000, 0⟩ qq569
                                                                            have qq580 := Cash.Proof.mulL _ _ _ _ _ _ qq576 qq577 (@Cash.Proof.aj ℝ qq5 qq578 qq579)
                                                                            have qq581 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq575)) qq580
                                                                            have qq582 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq562 qq563 qq566) qq581 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                              (@Cash.Proof.right0 ℝ _ qq578 qq579 _ _ _ (@Cash.Proof.aj ℝ _ _ qq578) (@Cash.Proof.aj ℝ _ _ qq579)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq585 := fun (qq583 : Cash.L.D qq454 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq50)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq53) qq449 qq453 _ _ 5 _ (@Cash.L.topD ℝ qq5 qq50) (Cash.L.refute _ _ qq442) qq448 qq583 rfl
                                                                            have qq586 := @Cash.L.unpackD ℝ qq5 qq454 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq585)
                                                                            have qq587 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq451) (@Eq.refl Bool true)
                                                                            have qq588 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq437) rfl
                                                                            let qq589 := Cash.Proof.leaf ⟨10000, 0, 0⟩ qq451
                                                                            let qq590 := Cash.Proof.leaf ⟨0, 10000, 0⟩ qq437
                                                                            have qq591 := Cash.Proof.mulL _ _ _ _ _ _ qq587 qq588 (@Cash.Proof.aj ℝ qq5 qq589 qq590)
                                                                            have qq592 := Cash.Proof.hmul _ _ _ _ _ qq586 (@Cash.Proof.hpos ℝ qq5 (⟨10000, 0, 0⟩) rfl) qq591
                                                                            have qq593 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq582 qq592 (@Cash.Proof.both ℝ _ _ _ qq589 qq590 _ _ _
                                                                              (@Cash.Proof.left0 ℝ _ _ qq579 qq589 _ _ (@Cash.Proof.aj ℝ _ _ qq589) (@Cash.Proof.aj ℝ _ _ qq579)) (@Cash.Proof.aj ℝ _ _ qq590) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq595 := Cash.Proof.pre (Cash.L.Lg qq79) 1 Cash.Proof.eps
                                                                            let qq596 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq595
                                                                            let qq597 := Cash.Proof.pre (Cash.L.Lg qq81) 1 Cash.Proof.eps
                                                                            let qq598 := Cash.Proof.node (Cash.Proof.node qq596 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq597)) qq340
                                                                            let qq599 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq597
                                                                            have qq600 := @Cash.Proof.cLeaf ℝ qq5 qq597 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq601 := @Cash.Proof.left1 ℝ _ qq596 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq597) qq599 Cash.Proof.z qq596 qq600 (@Cash.Proof.azr ℝ qq5 qq596)
                                                                            have qq602 := Cash.Proof.both _ _ _ _ _ _ _ qq601 qq337 (@Cash.Proof.azr ℝ qq5 qq596)
                                                                            have qq603 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq81) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq92)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq79) qq393 (@Cash.Proof.aj ℝ qq5 qq599 qq334) qq602
                                                                            have qq604 := @Cash.L.weaken ℝ _ qq79 1 3 rfl (Cash.L.refute _ _ qq356)
                                                                            have qq605 := fun (qq594 : Cash.L.D qq598 3) => Cash.L.orClash _ _ _ _ qq603 qq604 qq594
                                                                            have qq606 := @Cash.L.unpackD ℝ qq5 qq598 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq605)
                                                                            have qq607 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq333) rfl
                                                                            have qq608 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5120000, 0, 0⟩) (⟨5120000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq595) (@Eq.refl Bool true)
                                                                            have qq609 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq597) (@Eq.refl Bool true)
                                                                            let qq610 := Cash.Proof.leaf ⟨5120000, 0, 0⟩ qq595
                                                                            let qq611 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ qq597
                                                                            have qq612 := Cash.Proof.mulL _ _ _ _ _ _ qq608 qq609 (@Cash.Proof.aj ℝ qq5 qq610 qq611)
                                                                            let qq613 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ qq333
                                                                            have qq614 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq610 qq611) qq613
                                                                            have qq615 := Cash.Proof.heqMul _ _ _ qq606 (Cash.Proof.mulL _ _ _ _ _ _ qq612 qq607 qq614)
                                                                            let qq616 := Cash.Proof.node (Cash.Proof.leaf ⟨547206009595177582129920000, 0, 17856⟩ Cash.Proof.eps) qq578
                                                                            let qq617 := Cash.Proof.node qq616 qq589
                                                                            let qq618 := Cash.Proof.node qq617 qq610
                                                                            have qq619 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq617 qq610) (@Cash.Proof.aj ℝ qq5 qq618 qq611)
                                                                            let qq620 := Cash.Proof.node qq618 qq611
                                                                            let qq621 := Cash.Proof.node qq579 qq613
                                                                            have qq622 := Cash.Proof.both _ _ _ _ _ _ _ qq619 (@Cash.Proof.aj ℝ qq5 qq579 qq613) (@Cash.Proof.aj ℝ qq5 qq620 qq621)
                                                                            have qq623 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq620 qq621) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 789451385635968000000000000, 17856⟩ (Cash.Proof.pre
                                                                              (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq590)
                                                                            have qq624 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq593 qq615 (Cash.Proof.left0 _ _ _ _ _ qq622 qq623)
                                                                            have qq625 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq114
                                                                            have qq626 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq112
                                                                            let qq627 := Cash.Proof.pre (Cash.L.Lg qq114) 1 Cash.Proof.eps
                                                                            have qq628 := @Cash.Proof.aLeaf ℝ qq5 qq627 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq629 := @Cash.Proof.cLeaf ℝ qq5 qq627 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq630 := Cash.Proof.pre (Cash.L.Lg qq112) 1 Cash.Proof.eps
                                                                            let qq631 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq630
                                                                            have qq632 := Cash.Proof.left1 _ _ _ _ _ qq629 (@Cash.Proof.azr ℝ qq5 qq631)
                                                                            have qq633 := Cash.L.sqLinked _ _ _ _ _ _ qq625 qq626 qq297 qq628 qq632
                                                                            have qq634 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12800000000, 0, 0⟩) (⟨12800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq630) (@Eq.refl Bool true)
                                                                            have qq635 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨12800000000, 0, 0⟩) (⟨0, 25600000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq627) (@Eq.refl Bool true)
                                                                            let qq636 := Cash.Proof.leaf ⟨12800000000, 0, 0⟩ qq630
                                                                            let qq637 := Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq627
                                                                            have qq638 := Cash.Proof.mulL _ _ _ _ _ _ qq634 qq635 (@Cash.Proof.aj ℝ qq5 qq636 qq637)
                                                                            have qq639 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq633)) qq638
                                                                            let qq641 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 5 Cash.Proof.eps)
                                                                            let qq642 := Cash.Proof.pre (Cash.L.Lg qq641) 1 Cash.Proof.eps
                                                                            let qq643 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq642
                                                                            let qq644 := Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps
                                                                            let qq645 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq644
                                                                            let qq646 := Cash.Proof.node qq643 qq645
                                                                            have qq647 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq641
                                                                            have qq648 := And.right (And.right (And.right (And.right qq426)))
                                                                            have qq649 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq3) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                              (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq648
                                                                            have qq650 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq5 qq3)
                                                                            have qq651 := Cash.Proof.preB qq3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq652 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq651 rfl
                                                                            have qq653 := Cash.Proof.preB qq3 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq654 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq653 rfl
                                                                            have qq655 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq650 qq652) qq654
                                                                            have qq656 := Cash.Proof.preB qq3 _ _ _ 4 1 (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps)
                                                                            have qq657 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq656 rfl
                                                                            have qq658 := Cash.Proof.powSucc _ _ _ _ _ qq655 (@Cash.Proof.normAtom ℝ qq5 qq3) qq657
                                                                            let qq659 := Cash.Proof.pre qq3 1 Cash.Proof.eps
                                                                            have qq660 := @Cash.Proof.cLeaf ℝ qq5 qq659 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq661 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq3) qq660
                                                                            have qq662 := @Cash.Proof.aj ℝ qq5 qq641 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq659)
                                                                            have qq664 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq3) (@Cash.Proof.normAtom ℝ _ _)
                                                                            have qq665 := @Cash.Proof.cLeaf ℝ qq5 qq659 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq666 := @Cash.Proof.left1 ℝ _ qq641 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq659) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq659) Cash.Proof.z qq641 qq665 (@Cash.Proof.azr ℝ qq5 qq641)
                                                                            have qq667 := @Cash.Proof.cLeaf ℝ qq5 qq644 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq668 := Cash.Proof.left1 _ _ _ _ _ qq667 (@Cash.Proof.azr ℝ qq5 qq643)
                                                                            have qq672 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ qq5 qq642) (@Eq.refl Bool true)
                                                                            have qq673 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ qq5 qq644) rfl
                                                                            let qq674 := Cash.Proof.leaf ⟨1, 0, 3⟩ qq642
                                                                            let qq675 := Cash.Proof.leaf ⟨0, 1, 3⟩ qq644
                                                                            have qq676 := Cash.Proof.mulL _ _ _ _ _ _ qq672 qq673 (@Cash.Proof.aj ℝ qq5 qq674 qq675)
                                                                            let qq679 := Cash.Proof.pre (Cash.L.Lg qq27) 1 Cash.Proof.eps
                                                                            have qq680 := @Cash.Proof.aLeaf ℝ qq5 qq679 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq681 := @Cash.Proof.cLeaf ℝ qq5 qq679 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq682 := Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps
                                                                            let qq683 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq682
                                                                            have qq684 := Cash.Proof.left1 _ _ _ _ _ qq681 (@Cash.Proof.azr ℝ qq5 qq683)
                                                                            have qq685 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq27) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq25) qq520 qq680 qq684
                                                                            have qq686 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq682) (@Eq.refl Bool true)
                                                                            have qq687 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq679) (@Eq.refl Bool true)
                                                                            let qq688 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq682
                                                                            let qq689 := Cash.Proof.leaf ⟨0, 32, 0⟩ qq679
                                                                            have qq690 := Cash.Proof.mulL _ _ _ _ _ _ qq686 qq687 (@Cash.Proof.aj ℝ qq5 qq688 qq689)
                                                                            have qq691 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq685)) qq690
                                                                            let qq692 := Cash.Proof.pre (Cash.L.Lg qq83) 1 Cash.Proof.eps
                                                                            have qq693 := @Cash.Proof.aLeaf ℝ qq5 qq692 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq694 := @Cash.Proof.cLeaf ℝ qq5 qq692 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq695 := @Cash.Proof.left1 ℝ _ qq599 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq692) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq692) Cash.Proof.z qq599 qq694 (@Cash.Proof.azr ℝ qq5 qq599)
                                                                            have qq696 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq83) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq81) qq391 qq693 qq695
                                                                            have qq697 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5120000, 0, 0⟩) (⟨5120000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq597) rfl
                                                                            have qq698 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨5120000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq692) (@Eq.refl Bool true)
                                                                            let qq699 := Cash.Proof.leaf ⟨5120000, 0, 0⟩ qq597
                                                                            let qq700 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq692
                                                                            have qq701 := Cash.Proof.mulL _ _ _ _ _ _ qq697 qq698 (@Cash.Proof.aj ℝ qq5 qq699 qq700)
                                                                            have qq702 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq696)) qq701
                                                                            let qq703 := Cash.Proof.pre (Cash.L.Lg qq75) 1 Cash.Proof.eps
                                                                            have qq704 := @Cash.Proof.aLeaf ℝ qq5 qq703 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq705 := @Cash.Proof.cLeaf ℝ qq5 qq703 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq706 := Cash.Proof.pre (Cash.L.Lg qq73) 1 Cash.Proof.eps
                                                                            let qq707 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq706
                                                                            have qq708 := Cash.Proof.left1 _ _ _ _ _ qq705 (@Cash.Proof.azr ℝ qq5 qq707)
                                                                            have qq709 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq75) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq73) qq401 qq704 qq708
                                                                            have qq710 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280000, 0, 0⟩) (⟨1280000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq706) (@Eq.refl Bool true)
                                                                            have qq711 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1280000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq703) (@Eq.refl Bool true)
                                                                            let qq712 := Cash.Proof.leaf ⟨1280000, 0, 0⟩ qq706
                                                                            let qq713 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ qq703
                                                                            have qq714 := Cash.Proof.mulL _ _ _ _ _ _ qq710 qq711 (@Cash.Proof.aj ℝ qq5 qq712 qq713)
                                                                            have qq715 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq709)) qq714
                                                                            have qq716 := Cash.Proof.hadd _ _ _ _ _ qq702 qq715 (@Cash.Proof.right0 ℝ _ qq712 qq713 _ _ _ (@Cash.Proof.left0 ℝ _ qq699 qq700 qq712 _ _
                                                                              (@Cash.Proof.aj ℝ _ qq699 qq712) (@Cash.Proof.aj ℝ _ _ qq700)) (@Cash.Proof.aj ℝ _ _ qq713))
                                                                            let qq717 := Cash.Proof.node qq699 qq712
                                                                            let qq718 := Cash.Proof.node qq688 qq717
                                                                            have qq719 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq688 qq717) (@Cash.Proof.aj ℝ qq5 qq718 qq700)
                                                                            let qq720 := Cash.Proof.node qq718 qq700
                                                                            have qq721 := Cash.Proof.right0 _ _ _ _ _ qq719 (@Cash.Proof.aj ℝ qq5 qq720 qq713)
                                                                            have qq722 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq720 qq713) qq689
                                                                            have qq723 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq691 qq716 (Cash.Proof.left0 _ _ _ _ _ qq721 qq722)
                                                                            let qq725 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq692
                                                                            let qq726 := Cash.Proof.pre (Cash.L.Lg qq85) 1 Cash.Proof.eps
                                                                            let qq727 := Cash.Proof.node qq725 (Cash.Proof.node qq340 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq726))
                                                                            let qq728 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq726
                                                                            have qq729 := @Cash.Proof.cLeaf ℝ qq5 qq726 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq730 := Cash.Proof.both _ _ _ _ _ _ _ qq337 qq729 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq731 := Cash.Proof.left1 _ _ _ _ _ qq730 (@Cash.Proof.azr ℝ qq5 qq725)
                                                                            have qq732 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq85) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq92)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq83) qq388 (@Cash.Proof.ajs ℝ qq5 qq728 qq334) qq731
                                                                            have qq733 := @Cash.L.weaken ℝ _ qq83 1 3 rfl (Cash.L.refute _ _ qq352)
                                                                            have qq734 := fun (qq724 : Cash.L.D qq727 3) => Cash.L.orClash _ _ _ _ qq732 qq733 qq724
                                                                            have qq735 := @Cash.L.unpackD ℝ qq5 qq727 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq734)
                                                                            have qq736 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240000, 0, 0⟩) (⟨10240000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq692) rfl
                                                                            have qq737 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq333) rfl
                                                                            have qq738 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq726) rfl
                                                                            have qq739 := Cash.Proof.mulL _ _ _ _ _ _ qq737 qq738 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq740 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq333
                                                                            let qq741 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq726
                                                                            let qq742 := Cash.Proof.node qq740 qq741
                                                                            have qq743 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq692) qq742
                                                                            have qq744 := Cash.Proof.heqMul _ _ _ qq735 (Cash.Proof.mulL _ _ _ _ _ _ qq736 qq739 qq743)
                                                                            have qq745 := @Cash.Proof.cLeaf ℝ qq5 qq692 (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
                                                                            have qq746 := @Cash.Proof.left1 ℝ _ qq718 qq700 (Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq692) Cash.Proof.z qq718 qq745 (@Cash.Proof.azr ℝ qq5 qq718)
                                                                            have qq747 := Cash.Proof.left0 _ _ _ _ _ qq746 (@Cash.Proof.aj ℝ qq5 qq718 qq713)
                                                                            let qq748 := Cash.Proof.node qq718 qq713
                                                                            have qq749 := Cash.Proof.right0 _ _ _ _ _ qq747 (@Cash.Proof.aj ℝ qq5 qq748 qq742)
                                                                            have qq750 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq748 qq742) qq689
                                                                            have qq751 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq723 qq744 (Cash.Proof.left0 _ _ _ _ _ qq749 qq750)
                                                                            let qq752 := Cash.Proof.node qq636 qq674
                                                                            let qq753 := Cash.Proof.node qq752 qq718
                                                                            have qq754 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq752 qq718) (@Cash.Proof.aj ℝ qq5 qq753 qq713)
                                                                            let qq755 := Cash.Proof.node qq675 qq740
                                                                            have qq756 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq675 qq740) (@Cash.Proof.aj ℝ qq5 qq755 qq741)
                                                                            let qq757 := Cash.Proof.node qq753 qq713
                                                                            let qq758 := Cash.Proof.node qq755 qq741
                                                                            have qq759 := Cash.Proof.both _ _ _ _ _ _ _ qq754 qq756 (@Cash.Proof.aj ℝ qq5 qq757 qq758)
                                                                            have qq760 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq757 qq758) (Cash.Proof.node qq637 qq689)
                                                                            have qq761 := Cash.Proof.both _ _ _ _ _ _ _ qq759 (@Cash.Proof.aj ℝ qq5 qq637 qq689) qq760
                                                                            let qq764 := Cash.Proof.pre (Cash.L.Lg qq104) 1 Cash.Proof.eps
                                                                            let qq765 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq764
                                                                            let qq766 := Cash.Proof.pre (Cash.L.Lg qq106) 1 Cash.Proof.eps
                                                                            let qq767 := Cash.Proof.node (Cash.Proof.node qq765 qq236) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq766)
                                                                            have qq768 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq106
                                                                            have qq769 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq104
                                                                            let qq770 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq766
                                                                            have qq771 := Cash.Proof.left1 _ _ _ _ _ qq233 (@Cash.Proof.azr ℝ qq5 qq765)
                                                                            have qq772 := @Cash.Proof.cLeaf ℝ qq5 qq766 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq773 := Cash.Proof.both _ _ _ _ _ _ _ qq771 qq772 (@Cash.Proof.azr ℝ qq5 qq765)
                                                                            have qq774 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq768 qq132 qq769 qq307 (@Cash.Proof.ajs ℝ qq5 qq770 qq230) qq773
                                                                            have qq775 := @Cash.L.weaken ℝ _ qq104 1 3 rfl (Cash.L.refute _ _ qq266)
                                                                            have qq776 := fun (qq763 : Cash.L.D qq767 3) => Cash.L.orClash _ _ _ _ qq774 qq775 qq763
                                                                            have qq777 := @Cash.L.unpackD ℝ qq5 qq767 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq776)
                                                                            have qq778 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1600000000, 0, 0⟩) (⟨0, 1600000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq766) rfl
                                                                            have qq779 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1600000000, 0, 0⟩) (⟨1600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq764) (@Eq.refl Bool true)
                                                                            have qq780 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1600000000, 0, 0⟩) (⟨0, 1600000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq229) rfl
                                                                            let qq781 := Cash.Proof.leaf ⟨1600000000, 0, 0⟩ qq764
                                                                            let qq782 := Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq229
                                                                            have qq783 := Cash.Proof.mulL _ _ _ _ _ _ qq779 qq780 (@Cash.Proof.aj ℝ qq5 qq781 qq782)
                                                                            let qq784 := Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq766
                                                                            have qq785 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq781 qq782) qq784
                                                                            have qq786 := Cash.Proof.heqMul _ _ _ qq777 (Cash.Proof.mulL _ _ _ _ _ _ qq783 qq778 qq785)
                                                                            let qq788 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq703
                                                                            let qq789 := Cash.Proof.pre (Cash.L.Lg qq77) 1 Cash.Proof.eps
                                                                            let qq790 := Cash.Proof.node (Cash.Proof.node qq788 qq340) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq789)
                                                                            let qq791 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq789
                                                                            have qq792 := @Cash.Proof.left1 ℝ _ qq788 qq340 qq334 Cash.Proof.z qq788 qq337 (@Cash.Proof.azr ℝ qq5 qq788)
                                                                            have qq793 := @Cash.Proof.cLeaf ℝ qq5 qq789 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq794 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq788 qq340) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq789) qq334 qq791 qq788 Cash.Proof.z qq788 qq792 qq793
                                                                              (@Cash.Proof.azr ℝ qq5 qq788)
                                                                            have qq795 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq77) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq92)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq75) qq398 (@Cash.Proof.ajs ℝ qq5 qq791 qq334) qq794
                                                                            have qq796 := @Cash.L.weaken ℝ _ qq75 1 3 rfl (Cash.L.refute _ _ qq360)
                                                                            have qq797 := fun (qq787 : Cash.L.D qq790 3) => Cash.L.orClash _ _ _ _ qq795 qq796 qq787
                                                                            have qq798 := @Cash.L.unpackD ℝ qq5 qq790 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq797)
                                                                            have qq799 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq789) rfl
                                                                            have qq800 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560000, 0, 0⟩) (⟨2560000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq703) rfl
                                                                            have qq801 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq333) rfl
                                                                            let qq802 := Cash.Proof.leaf ⟨2560000, 0, 0⟩ qq703
                                                                            let qq803 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ qq333
                                                                            have qq804 := Cash.Proof.mulL _ _ _ _ _ _ qq800 qq801 (@Cash.Proof.aj ℝ qq5 qq802 qq803)
                                                                            let qq805 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ qq789
                                                                            have qq806 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq802 qq803) qq805
                                                                            have qq807 := Cash.Proof.heqMul _ _ _ qq798 (Cash.Proof.mulL _ _ _ _ _ _ qq804 qq799 qq806)
                                                                            have qq808 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq138
                                                                            let qq809 := Cash.Proof.pre (Cash.L.Lg qq138) 1 Cash.Proof.eps
                                                                            have qq810 := @Cash.Proof.aLeaf ℝ qq5 qq809 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq811 := @Cash.Proof.cLeaf ℝ qq5 qq809 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq812 := @Cash.Proof.left1 ℝ _ qq235 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq809) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq809) Cash.Proof.z qq235 qq811 (@Cash.Proof.azr ℝ qq5 qq235)
                                                                            have qq813 := Cash.L.sqLinked _ _ _ _ _ _ qq808 qq225 qq214 qq810 qq812
                                                                            have qq814 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq227) rfl
                                                                            have qq815 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨0, 2000000000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq809) (@Eq.refl Bool true)
                                                                            let qq816 := Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq227
                                                                            let qq817 := Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ qq809
                                                                            have qq818 := Cash.Proof.mulL _ _ _ _ _ _ qq814 qq815 (@Cash.Proof.aj ℝ qq5 qq816 qq817)
                                                                            have qq819 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq813)) qq818
                                                                            let qq820 := Cash.Proof.node qq802 qq816
                                                                            have qq821 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq802 qq816) (@Cash.Proof.aj ℝ qq5 qq820 qq817)
                                                                            let qq822 := Cash.Proof.node qq820 qq817
                                                                            have qq823 := Cash.Proof.left0 _ _ _ _ _ qq821 (@Cash.Proof.aj ℝ qq5 qq822 qq803)
                                                                            have qq824 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq822 qq803) qq805
                                                                            have qq825 := Cash.Proof.hadd _ _ _ _ _ qq807 qq819 (Cash.Proof.left0 _ _ _ _ _ qq823 qq824)
                                                                            have qq826 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq140
                                                                            let qq827 := Cash.Proof.pre (Cash.L.Lg qq140) 1 Cash.Proof.eps
                                                                            have qq828 := @Cash.Proof.aLeaf ℝ qq5 qq827 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq829 := @Cash.Proof.cLeaf ℝ qq5 qq827 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq830 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq809)
                                                                            have qq831 := Cash.L.sqLinked _ _ _ _ _ _ qq826 qq808 qq211 qq828 (Cash.Proof.left1 _ _ _ _ _ qq829 qq830)
                                                                            have qq832 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000000000, 0, 0⟩) (⟨2000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq809) rfl
                                                                            have qq833 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2000000000000, 0, 0⟩) (⟨0, 4000000000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq827) (@Eq.refl Bool true)
                                                                            let qq834 := Cash.Proof.leaf ⟨0, 4000000000000, 0⟩ qq827
                                                                            have qq835 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ qq809) qq834
                                                                            have qq836 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq831)) (Cash.Proof.mulL _ _ _ _ _ _ qq832 qq833 qq835)
                                                                            have qq837 := @Cash.Proof.cLeaf ℝ qq5 qq809 (⟨0, 2000000000000, 0⟩) (⟨2000000000000, 0, 0⟩) rfl
                                                                            have qq838 := @Cash.Proof.left1 ℝ _ qq820 qq817 (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ qq809) Cash.Proof.z qq820 qq837 (@Cash.Proof.azr ℝ qq5 qq820)
                                                                            let qq839 := Cash.Proof.node qq803 qq834
                                                                            have qq840 := Cash.Proof.both _ _ _ _ _ _ _ qq838 (@Cash.Proof.aj ℝ qq5 qq803 qq834) (@Cash.Proof.aj ℝ qq5 qq820 qq839)
                                                                            have qq841 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq820 qq839) qq805
                                                                            have qq842 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq825 qq836 (Cash.Proof.left0 _ _ _ _ _ qq840 qq841)
                                                                            let qq843 := Cash.Proof.pre (Cash.L.Lg qq98) 1 Cash.Proof.eps
                                                                            have qq844 := @Cash.Proof.aLeaf ℝ qq5 qq843 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq845 := @Cash.Proof.cLeaf ℝ qq5 qq843 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq846 := @Cash.Proof.left1 ℝ _ qq339 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq843) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq843) Cash.Proof.z qq339 qq845 (@Cash.Proof.azr ℝ qq5 qq339)
                                                                            have qq847 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq98) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq96) qq317 qq844 qq846
                                                                            have qq848 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq331) rfl
                                                                            have qq849 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨100000000, 0, 0⟩) (⟨0, 200000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq843) (@Eq.refl Bool true)
                                                                            let qq850 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq331
                                                                            let qq851 := Cash.Proof.leaf ⟨0, 200000000, 0⟩ qq843
                                                                            have qq852 := Cash.Proof.mulL _ _ _ _ _ _ qq848 qq849 (@Cash.Proof.aj ℝ qq5 qq850 qq851)
                                                                            have qq853 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq847)) qq852
                                                                            let qq854 := Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps
                                                                            have qq855 := @Cash.Proof.aLeaf ℝ qq5 qq854 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq856 := @Cash.Proof.cLeaf ℝ qq5 qq854 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq857 := Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps
                                                                            let qq858 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq857
                                                                            have qq859 := Cash.Proof.left1 _ _ _ _ _ qq856 (@Cash.Proof.azr ℝ qq5 qq858)
                                                                            have qq860 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq41) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq39) qq503 qq855 qq859
                                                                            have qq861 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq857) (@Eq.refl Bool true)
                                                                            have qq862 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq854) (@Eq.refl Bool true)
                                                                            let qq863 := Cash.Proof.leaf ⟨512, 0, 0⟩ qq857
                                                                            let qq864 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq854
                                                                            have qq865 := Cash.Proof.mulL _ _ _ _ _ _ qq861 qq862 (@Cash.Proof.aj ℝ qq5 qq863 qq864)
                                                                            have qq866 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq860)) qq865
                                                                            have qq867 := Cash.Proof.hadd _ _ _ _ _ qq853 qq866 (@Cash.Proof.both ℝ _ qq850 qq851 qq863 qq864 _ _ _ (@Cash.Proof.aj ℝ _ qq850 qq863)
                                                                              (@Cash.Proof.ajs ℝ _ qq851 qq864) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq868 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq842 qq867 (@Cash.Proof.both ℝ _ _ qq805 _ _ _ _ _
                                                                              (@Cash.Proof.left0 ℝ _ qq820 qq839 _ _ _ (@Cash.Proof.aj ℝ _ qq820 _) (@Cash.Proof.aj ℝ _ _ qq839)) (@Cash.Proof.aj ℝ _ qq805 _) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq869 := Cash.Proof.node qq850 qq863
                                                                            let qq870 := Cash.Proof.node qq820 qq869
                                                                            let qq871 := Cash.Proof.node qq782 qq803
                                                                            have qq872 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq782 qq803) (@Cash.Proof.aj ℝ qq5 qq871 qq834)
                                                                            let qq873 := Cash.Proof.node qq781 qq870
                                                                            let qq874 := Cash.Proof.node qq871 qq834
                                                                            have qq875 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq781 qq870) qq872 (@Cash.Proof.aj ℝ qq5 qq873 qq874)
                                                                            let qq876 := Cash.Proof.node qq851 qq784
                                                                            have qq877 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq784 qq851) (@Cash.Proof.aj ℝ qq5 qq864 qq876)
                                                                            let qq878 := Cash.Proof.node qq864 qq876
                                                                            have qq879 := Cash.Proof.right1 _ _ _ _ _ qq877 (@Cash.Proof.aj ℝ qq5 qq805 qq878)
                                                                            have qq880 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq873 qq874) (Cash.Proof.node qq805 qq878)
                                                                            have qq881 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq786 qq868 (Cash.Proof.both _ _ _ _ _ _ _ qq875 qq879 qq880)
                                                                            have qq882 := @Cash.Proof.cLeaf ℝ qq5 qq703 (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
                                                                            have qq883 := @Cash.Proof.right0 ℝ _ qq802 qq816 qq713 Cash.Proof.z qq816 qq882 (@Cash.Proof.azl ℝ qq5 qq816)
                                                                            let qq884 := Cash.Proof.node qq816 qq869
                                                                            have qq885 := @Cash.Proof.right0 ℝ _ qq820 qq869 qq713 qq816 qq884 qq883 (@Cash.Proof.aj ℝ qq5 qq816 qq869)
                                                                            have qq886 := Cash.Proof.right1 _ _ _ _ _ qq885 (@Cash.Proof.aj ℝ qq5 qq781 qq884)
                                                                            let qq887 := Cash.Proof.node qq781 qq884
                                                                            have qq888 := Cash.Proof.left1 _ _ _ _ _ qq886 (@Cash.Proof.aj ℝ qq5 qq753 qq887)
                                                                            have qq889 := @Cash.Proof.aLeaf ℝ qq5 qq333 (⟨0, 10240000, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 12800000, 0⟩) rfl
                                                                            let qq890 := Cash.Proof.node qq675 qq782
                                                                            let qq891 := Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq333
                                                                            have qq892 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq675 qq782) qq889 (@Cash.Proof.aj ℝ qq5 qq890 qq891)
                                                                            let qq893 := Cash.Proof.node qq890 qq891
                                                                            let qq894 := Cash.Proof.node qq741 qq834
                                                                            have qq895 := Cash.Proof.both _ _ _ _ _ _ _ qq892 (@Cash.Proof.aj ℝ qq5 qq741 qq834) (@Cash.Proof.aj ℝ qq5 qq893 qq894)
                                                                            let qq896 := Cash.Proof.node qq753 qq887
                                                                            let qq897 := Cash.Proof.node qq893 qq894
                                                                            have qq898 := Cash.Proof.both _ _ _ _ _ _ _ qq888 qq895 (@Cash.Proof.aj ℝ qq5 qq896 qq897)
                                                                            let qq899 := Cash.Proof.node qq689 qq864
                                                                            have qq900 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq689 qq864) (@Cash.Proof.aj ℝ qq5 qq899 qq876)
                                                                            let qq901 := Cash.Proof.node qq805 qq637
                                                                            let qq902 := Cash.Proof.node qq899 qq876
                                                                            have qq903 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq637 qq805) qq900 (@Cash.Proof.aj ℝ qq5 qq901 qq902)
                                                                            have qq904 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq896 qq897) (Cash.Proof.node qq901 qq902)
                                                                            have qq906 := @Cash.Proof.cLeaf ℝ qq5 qq597 (⟨0, 5120000, 0⟩) (⟨5120000, 0, 0⟩) rfl
                                                                            have qq907 := @Cash.Proof.right0 ℝ _ qq699 qq712 qq611 Cash.Proof.z qq712 qq906 (@Cash.Proof.azl ℝ qq5 qq712)
                                                                            let qq908 := Cash.Proof.node qq688 qq712
                                                                            have qq909 := @Cash.Proof.right1 ℝ _ qq688 qq717 qq611 qq712 qq908 qq907 (@Cash.Proof.aj ℝ qq5 qq688 qq712)
                                                                            have qq910 := Cash.Proof.right1 _ _ _ _ _ qq909 (@Cash.Proof.aj ℝ qq5 qq752 qq908)
                                                                            let qq911 := Cash.Proof.node qq752 qq908
                                                                            have qq912 := Cash.Proof.right0 _ _ _ _ _ qq910 (@Cash.Proof.aj ℝ qq5 qq911 qq887)
                                                                            let qq913 := Cash.Proof.node qq911 qq887
                                                                            have qq914 := Cash.Proof.left1 _ _ _ _ _ qq912 (@Cash.Proof.aj ℝ qq5 qq618 qq913)
                                                                            have qq915 := @Cash.Proof.aLeaf ℝ qq5 qq333 (⟨0, 5120000, 0⟩) (⟨0, 12800000, 0⟩) (⟨0, 17920000, 0⟩) rfl
                                                                            let qq916 := Cash.Proof.node qq782 qq579
                                                                            have qq917 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq579 qq782) (@Cash.Proof.aj ℝ qq5 qq675 qq916)
                                                                            let qq918 := Cash.Proof.node qq675 qq916
                                                                            let qq919 := Cash.Proof.leaf ⟨0, 17920000, 0⟩ qq333
                                                                            have qq920 := Cash.Proof.both _ _ _ _ _ _ _ qq917 qq915 (@Cash.Proof.aj ℝ qq5 qq918 qq919)
                                                                            let qq921 := Cash.Proof.node qq918 qq919
                                                                            have qq922 := Cash.Proof.right0 _ _ _ _ _ qq920 (@Cash.Proof.aj ℝ qq5 qq921 qq894)
                                                                            have qq923 := Cash.Proof.both _ _ _ _ _ _ _ qq914 qq922 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq924 := Cash.Proof.node qq590 qq901
                                                                            have qq925 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 789451385635968000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq924
                                                                            have qq926 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq590 qq901) qq925
                                                                            let qq927 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 789451385635968000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq924
                                                                            have qq928 := Cash.Proof.right0 _ _ _ _ _ qq926 (@Cash.Proof.aj ℝ qq5 qq927 qq902)
                                                                            have qq929 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node (Cash.Proof.node qq618 qq913) (Cash.Proof.node qq921 qq894)) (Cash.Proof.node qq927 qq902)
                                                                            let qq931 := Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps
                                                                            have qq932 := @Cash.Proof.aLeaf ℝ qq5 qq931 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq933 := @Cash.Proof.cLeaf ℝ qq5 qq931 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq934 := Cash.Proof.pre (Cash.L.Lg qq21) 1 Cash.Proof.eps
                                                                            let qq935 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq934
                                                                            have qq936 := Cash.Proof.left1 _ _ _ _ _ qq933 (@Cash.Proof.azr ℝ qq5 qq935)
                                                                            have qq937 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq23) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq21) qq526 qq932 qq936
                                                                            have qq938 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq934) (@Eq.refl Bool true)
                                                                            have qq939 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq931) (@Eq.refl Bool true)
                                                                            let qq940 := Cash.Proof.leaf ⟨8, 0, 0⟩ qq934
                                                                            let qq941 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq931
                                                                            have qq942 := Cash.Proof.mulL _ _ _ _ _ _ qq938 qq939 (@Cash.Proof.aj ℝ qq5 qq940 qq941)
                                                                            have qq943 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq937)) qq942
                                                                            let qq945 := Cash.Proof.pre (Cash.L.Lg qq122) 1 Cash.Proof.eps
                                                                            let qq946 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq945
                                                                            let qq947 := Cash.Proof.pre (Cash.L.Lg qq124) 1 Cash.Proof.eps
                                                                            let qq948 := Cash.Proof.node qq946 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq947) qq236)
                                                                            have qq949 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq124
                                                                            have qq950 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq122
                                                                            let qq951 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq947
                                                                            have qq952 := @Cash.Proof.cLeaf ℝ qq5 qq947 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq953 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq947) qq236 qq951 qq230 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq952 qq233
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq954 := Cash.Proof.left1 _ _ _ _ _ qq953 (@Cash.Proof.azr ℝ qq5 qq946)
                                                                            have qq955 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq949 qq132 qq950 qq284 (@Cash.Proof.aj ℝ qq5 qq951 qq230) qq954
                                                                            have qq956 := @Cash.L.weaken ℝ _ qq122 1 3 rfl (Cash.L.refute _ _ qq248)
                                                                            have qq957 := fun (qq944 : Cash.L.D qq948 3) => Cash.L.orClash _ _ _ _ qq955 qq956 qq944
                                                                            have qq958 := @Cash.L.unpackD ℝ qq5 qq948 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq957)
                                                                            have qq959 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨102400000000, 0, 0⟩) (⟨102400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq945) (@Eq.refl Bool true)
                                                                            have qq960 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨102400000000, 0, 0⟩) (⟨0, 102400000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq947) (@Eq.refl Bool true)
                                                                            have qq961 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨102400000000, 0, 0⟩) (⟨0, 102400000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq229) rfl
                                                                            let qq962 := Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq947
                                                                            let qq963 := Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq229
                                                                            have qq964 := Cash.Proof.mulL _ _ _ _ _ _ qq960 qq961 (@Cash.Proof.aj ℝ qq5 qq962 qq963)
                                                                            let qq965 := Cash.Proof.leaf ⟨102400000000, 0, 0⟩ qq945
                                                                            let qq966 := Cash.Proof.node qq962 qq963
                                                                            have qq967 := Cash.Proof.mulL _ _ _ _ _ _ qq959 qq964 (@Cash.Proof.aj ℝ qq5 qq965 qq966)
                                                                            have qq968 := Cash.Proof.hadd _ _ _ _ _ qq943 (Cash.Proof.heqMul _ _ _ qq958 qq967) (@Cash.Proof.left0 ℝ _ qq940 qq941 _ _ _
                                                                              (@Cash.Proof.right0 ℝ _ qq965 qq966 qq940 _ _ (@Cash.Proof.aj ℝ _ qq940 qq965) (@Cash.Proof.aj ℝ _ _ qq966)) (@Cash.Proof.aj ℝ _ _ qq941))
                                                                            have qq969 := @Cash.Proof.aLeaf ℝ qq5 qq644 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq970 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps)
                                                                            have qq971 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq970
                                                                            have qq972 := @Cash.Proof.cLeaf ℝ qq5 qq644 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq973 := Cash.Proof.pre (Cash.L.Lg qq970) 1 Cash.Proof.eps
                                                                            have qq974 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq973)
                                                                            have qq975 := Cash.L.sqLinked _ _ _ _ _ _ qq664 qq971 qq652 qq969 (Cash.Proof.left0 _ _ _ _ _ qq972 qq974)
                                                                            have qq976 := @Cash.Proof.cLeaf ℝ qq5 qq973 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq977 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq644) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq973) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq644) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq973) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq972 qq976 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq978 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq644) rfl
                                                                            have qq979 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq973) (@Eq.refl Bool true)
                                                                            let qq980 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq644
                                                                            let qq981 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq973
                                                                            have qq982 := Cash.Proof.mulL _ _ _ _ _ _ qq978 qq979 (@Cash.Proof.aj ℝ qq5 qq980 qq981)
                                                                            have qq983 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq982 (Cash.L.negD _ _ 4 qq977 (Cash.L.packD _ _ qq975))
                                                                            have qq984 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq980 qq981) Cash.Proof.Kind.eq qq983
                                                                            let qq985 := Cash.Proof.node qq940 qq965
                                                                            let qq986 := Cash.Proof.node qq985 qq980
                                                                            have qq987 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq985 qq980) (@Cash.Proof.aj ℝ qq5 qq986 qq966)
                                                                            let qq988 := Cash.Proof.node qq986 qq966
                                                                            have qq989 := Cash.Proof.left0 _ _ _ _ _ qq987 (@Cash.Proof.aj ℝ qq5 qq988 qq941)
                                                                            have qq990 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq988 qq941) qq981
                                                                            have qq991 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq968 qq984 (Cash.Proof.right0 _ _ _ _ _ qq989 qq990)
                                                                            let qq992 := Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps
                                                                            have qq993 := @Cash.Proof.aLeaf ℝ qq5 qq992 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq994 := @Cash.Proof.cLeaf ℝ qq5 qq992 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq995 := Cash.Proof.pre (Cash.L.Lg qq87) 1 Cash.Proof.eps
                                                                            let qq996 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq995
                                                                            have qq997 := Cash.Proof.left1 _ _ _ _ _ qq994 (@Cash.Proof.azr ℝ qq5 qq996)
                                                                            have qq998 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq89) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq87) qq383 qq993 qq997
                                                                            have qq999 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20480000, 0, 0⟩) (⟨20480000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq995) (@Eq.refl Bool true)
                                                                            have qq1000 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20480000, 0, 0⟩) (⟨0, 40960000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq992) (@Eq.refl Bool true)
                                                                            let qq1001 := Cash.Proof.leaf ⟨20480000, 0, 0⟩ qq995
                                                                            let qq1002 := Cash.Proof.leaf ⟨0, 40960000, 0⟩ qq992
                                                                            have qq1003 := Cash.Proof.mulL _ _ _ _ _ _ qq999 qq1000 (@Cash.Proof.aj ℝ qq5 qq1001 qq1002)
                                                                            have qq1004 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq998)) qq1003
                                                                            have qq1005 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq126
                                                                            let qq1006 := Cash.Proof.pre (Cash.L.Lg qq126) 1 Cash.Proof.eps
                                                                            have qq1007 := @Cash.Proof.aLeaf ℝ qq5 qq1006 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1008 := @Cash.Proof.cLeaf ℝ qq5 qq1006 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1009 := @Cash.Proof.left1 ℝ _ qq951 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1006) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1006) Cash.Proof.z qq951 qq1008
                                                                              (@Cash.Proof.azr ℝ qq5 qq951)
                                                                            have qq1010 := Cash.L.sqLinked _ _ _ _ _ _ qq1005 qq949 qq282 qq1007 qq1009
                                                                            have qq1011 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨102400000000, 0, 0⟩) (⟨102400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq947) rfl
                                                                            have qq1012 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨102400000000, 0, 0⟩) (⟨0, 204800000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1006) (@Eq.refl Bool true)
                                                                            let qq1013 := Cash.Proof.leaf ⟨102400000000, 0, 0⟩ qq947
                                                                            let qq1014 := Cash.Proof.leaf ⟨0, 204800000000, 0⟩ qq1006
                                                                            have qq1015 := Cash.Proof.mulL _ _ _ _ _ _ qq1011 qq1012 (@Cash.Proof.aj ℝ qq5 qq1013 qq1014)
                                                                            have qq1016 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1010)) qq1015
                                                                            have qq1017 := Cash.Proof.hadd _ _ _ _ _ qq1004 qq1016 (@Cash.Proof.right0 ℝ _ qq1013 qq1014 _ _ _ (@Cash.Proof.left0 ℝ _ qq1001 qq1002 qq1013 _ _
                                                                              (@Cash.Proof.aj ℝ _ qq1001 qq1013) (@Cash.Proof.aj ℝ _ _ qq1002)) (@Cash.Proof.aj ℝ _ _ qq1014))
                                                                            have qq1020 := fun (qq1018 : Cash.L.D qq237 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq132 qq225 qq226 qq231 _ _ 5 2 (@Cash.L.topD ℝ qq5 qq131)
                                                                              (Cash.L.refute _ _ qq201) qq224 (@Cash.L.negD ℝ _ qq237 _ 1 qq234 qq1018) rfl
                                                                            have qq1021 := Cash.L.negD _ _ _ qq234 (Cash.L.refute _ _ qq1020)
                                                                            have qq1022 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq227) qq230) Cash.Proof.Kind.ge qq1021
                                                                            have qq1023 := @Cash.Proof.hpos ℝ qq5 (⟨1000000000000, 0, 0⟩) rfl
                                                                            have qq1024 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq227) rfl
                                                                            have qq1025 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq229) rfl
                                                                            have qq1026 := Cash.Proof.mulL _ _ _ _ _ _ qq1024 qq1025 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1027 := @Cash.Proof.aLeaf ℝ qq5 qq764 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1028 := @Cash.Proof.cLeaf ℝ qq5 qq764 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1029 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq569)
                                                                            have qq1030 := Cash.L.sqLinked _ _ _ _ _ _ qq769 qq567 qq310 qq1027 (Cash.Proof.left0 _ _ _ _ _ qq1028 qq1029)
                                                                            have qq1031 := @Cash.Proof.cLeaf ℝ qq5 qq569 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1032 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq764) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq569) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq764) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq569) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1028 qq1031 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1033 := Cash.L.negD _ _ 4 qq1032 (Cash.L.packD _ _ qq1030)
                                                                            have qq1034 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq764) rfl
                                                                            have qq1035 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq569) rfl
                                                                            let qq1036 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq569
                                                                            have qq1037 := Cash.Proof.mulL _ _ _ _ _ _ qq1034 qq1035 (@Cash.Proof.aj ℝ qq5 qq765 qq1036)
                                                                            have qq1038 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1037 qq1033
                                                                            have qq1039 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq765 qq1036) Cash.Proof.Kind.eq qq1038
                                                                            have qq1040 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1600000000, 0⟩) (⟨0, 1600000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq764) rfl
                                                                            have qq1041 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1600000000, 0⟩) (⟨800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq569) rfl
                                                                            let qq1042 := Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq764
                                                                            let qq1043 := Cash.Proof.leaf ⟨800000000, 0, 0⟩ qq569
                                                                            have qq1044 := Cash.Proof.mulL _ _ _ _ _ _ qq1040 qq1041 (@Cash.Proof.aj ℝ qq5 qq1042 qq1043)
                                                                            have qq1045 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1022 qq1023 qq1026) (Cash.Proof.heqMul _ _ _ qq1039 qq1044)
                                                                              (@Cash.Proof.both ℝ _ _ _ qq1042 qq1043 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq1042) (@Cash.Proof.aj ℝ _ _ qq1043) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq1046 := Cash.Proof.node qq1001 qq1013
                                                                            let qq1047 := Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq229) qq1043
                                                                            let qq1048 := Cash.Proof.node qq1046 qq1047
                                                                            have qq1049 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1046 qq1047) (@Cash.Proof.aj ℝ qq5 qq1048 qq1002)
                                                                            let qq1050 := Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq227
                                                                            let qq1051 := Cash.Proof.node qq1042 qq1050
                                                                            let qq1052 := Cash.Proof.node qq1048 qq1002
                                                                            have qq1053 := Cash.Proof.right1 _ _ _ _ _ qq1049 (@Cash.Proof.aj ℝ qq5 qq1051 qq1052)
                                                                            have qq1054 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1051 qq1052) qq1014
                                                                            have qq1055 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1017 qq1045 (Cash.Proof.left0 _ _ _ _ _ qq1053 qq1054)
                                                                            have qq1056 := @Cash.Proof.cLeaf ℝ qq5 qq947 (⟨0, 102400000000, 0⟩) (⟨102400000000, 0, 0⟩) rfl
                                                                            have qq1057 := @Cash.Proof.right1 ℝ _ qq1001 qq1013 qq962 Cash.Proof.z qq1001 qq1056 (@Cash.Proof.azr ℝ qq5 qq1001)
                                                                            have qq1058 := @Cash.Proof.aLeaf ℝ qq5 qq229 (⟨0, 102400000000, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨897600000000, 0, 0⟩) rfl
                                                                            let qq1059 := Cash.Proof.leaf ⟨897600000000, 0, 0⟩ qq229
                                                                            have qq1060 := Cash.Proof.right0 _ _ _ _ _ qq1058 (@Cash.Proof.aj ℝ qq5 qq1059 qq1043)
                                                                            let qq1061 := Cash.Proof.node qq1059 qq1043
                                                                            have qq1062 := Cash.Proof.both _ _ _ _ _ _ _ qq1057 qq1060 (@Cash.Proof.aj ℝ qq5 qq1001 qq1061)
                                                                            let qq1063 := Cash.Proof.node qq1001 qq1061
                                                                            have qq1064 := Cash.Proof.left1 _ _ _ _ _ qq1062 (@Cash.Proof.aj ℝ qq5 qq986 qq1063)
                                                                            let qq1065 := Cash.Proof.node qq986 qq1063
                                                                            have qq1066 := Cash.Proof.left0 _ _ _ _ _ qq1064 (@Cash.Proof.aj ℝ qq5 qq1065 qq941)
                                                                            let qq1067 := Cash.Proof.node qq1065 qq941
                                                                            have qq1068 := Cash.Proof.right0 _ _ _ _ _ qq1066 (@Cash.Proof.aj ℝ qq5 qq1067 qq1002)
                                                                            let qq1069 := Cash.Proof.node qq1067 qq1002
                                                                            have qq1070 := Cash.Proof.right1 _ _ _ _ _ qq1068 (@Cash.Proof.aj ℝ qq5 qq1051 qq1069)
                                                                            have qq1071 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1051 qq1069) (Cash.Proof.node qq1014 qq981)
                                                                            have qq1072 := Cash.Proof.both _ _ _ _ _ _ _ qq1070 (@Cash.Proof.ajs ℝ qq5 qq981 qq1014) qq1071
                                                                            have qq1073 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq991 qq1055 qq1072
                                                                            let qq1074 := Cash.Proof.pre (Cash.L.Lg qq17) 1 Cash.Proof.eps
                                                                            have qq1075 := @Cash.Proof.aLeaf ℝ qq5 qq1074 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1076 := @Cash.Proof.cLeaf ℝ qq5 qq1074 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1077 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq1074
                                                                            let qq1078 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq1074
                                                                            have qq1079 := @Cash.Proof.left1 ℝ _ qq11 qq1077 qq1078 Cash.Proof.z qq11 qq1076 (@Cash.Proof.azr ℝ qq5 qq11)
                                                                            have qq1080 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq17) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq9) qq533 qq1075 qq1079
                                                                            have qq1083 := fun (qq1081 : Cash.L.D qq341 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq92)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq96) qq330 qq335 _ _ 5 2 (@Cash.L.topD ℝ qq5 qq92) (Cash.L.refute _ _ qq274) qq329
                                                                              (@Cash.L.negD ℝ _ qq341 _ 1 qq338 qq1081) rfl
                                                                            have qq1084 := Cash.L.negD _ _ _ qq338 (Cash.L.refute _ _ qq1083)
                                                                            have qq1085 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq331) qq334) Cash.Proof.Kind.ge qq1084
                                                                            have qq1086 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq331) rfl
                                                                            have qq1087 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq333) rfl
                                                                            have qq1088 := Cash.Proof.mulL _ _ _ _ _ _ qq1086 qq1087 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1089 := Cash.Proof.hmul _ _ _ _ _ qq1085 (@Cash.Proof.hpos ℝ qq5 (⟨100000000, 0, 0⟩) rfl) qq1088
                                                                            have qq1090 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1080)) qq1089 (@Cash.Proof.left0 ℝ _ qq11 qq1077 _ _ _
                                                                              (@Cash.Proof.right1 ℝ _ _ _ qq11 _ _ (@Cash.Proof.aj ℝ _ qq11 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq1077))
                                                                            let qq1092 := Cash.Proof.node (Cash.Proof.node qq452 qq683) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq931)
                                                                            have qq1093 := @Cash.Proof.cLeaf ℝ qq5 qq451 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1094 := @Cash.Proof.cLeaf ℝ qq5 qq682 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1095 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq451) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq682) qq452 qq683 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1093 qq1094 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1096 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq931)
                                                                            have qq1097 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq25) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq50)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq23) qq523 (@Cash.Proof.ajs ℝ qq5 qq683 qq452) (Cash.Proof.left0 _ _ _ _ _ qq1095 qq1096)
                                                                            have qq1098 := @Cash.L.weaken ℝ _ qq23 1 3 rfl (Cash.L.refute _ _ qq482)
                                                                            have qq1099 := @Cash.Proof.cLeaf ℝ qq5 qq931 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1100 := @Cash.Proof.cLeaf ℝ qq5 qq451 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1101 := @Cash.Proof.cLeaf ℝ qq5 qq682 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1102 := @Cash.Proof.both ℝ _ qq452 qq683 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq451) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq682) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1100 qq1101 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1103 := Cash.Proof.both _ _ _ _ _ _ _ qq1102 qq1099 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1105 := fun (qq1091 : Cash.L.D qq1092 3) => Cash.L.orClash _ _ _ _ qq1097 qq1098 (Cash.L.negD _ _ _ qq1103 qq1091)
                                                                            have qq1106 := @Cash.L.unpackD ℝ qq5 qq1092 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1105)
                                                                            have qq1107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq931) rfl
                                                                            have qq1108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq451) rfl
                                                                            have qq1109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq682) rfl
                                                                            let qq1110 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq451
                                                                            let qq1111 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq682
                                                                            have qq1112 := Cash.Proof.mulL _ _ _ _ _ _ qq1108 qq1109 (@Cash.Proof.aj ℝ qq5 qq1110 qq1111)
                                                                            let qq1113 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq931
                                                                            have qq1114 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1110 qq1111) qq1113
                                                                            have qq1115 := Cash.Proof.heqMul _ _ _ qq1106 (Cash.Proof.mulL _ _ _ _ _ _ qq1112 qq1107 qq1114)
                                                                            let qq1116 := Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps
                                                                            have qq1117 := @Cash.Proof.aLeaf ℝ qq5 qq1116 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1118 := @Cash.Proof.cLeaf ℝ qq5 qq1116 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1119 := Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps
                                                                            let qq1120 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1119
                                                                            have qq1121 := Cash.Proof.left1 _ _ _ _ _ qq1118 (@Cash.Proof.azr ℝ qq5 qq1120)
                                                                            have qq1122 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq37) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq35) qq508 qq1117 qq1121
                                                                            have qq1123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1119) (@Eq.refl Bool true)
                                                                            have qq1124 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨256, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1116) (@Eq.refl Bool true)
                                                                            let qq1125 := Cash.Proof.leaf ⟨256, 0, 0⟩ qq1119
                                                                            let qq1126 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq1116
                                                                            have qq1127 := Cash.Proof.mulL _ _ _ _ _ _ qq1123 qq1124 (@Cash.Proof.aj ℝ qq5 qq1125 qq1126)
                                                                            have qq1128 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1122)) qq1127
                                                                            have qq1129 := Cash.Proof.hadd _ _ _ _ _ qq1115 qq1128 (@Cash.Proof.right0 ℝ _ qq1125 qq1126 _ _ _ (@Cash.Proof.left1 ℝ _ _ qq1113 qq1125 _ _
                                                                              (@Cash.Proof.aj ℝ _ qq1113 qq1125) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq1126))
                                                                            let qq1130 := Cash.Proof.leaf ⟨0, 100000000, 0⟩ qq331
                                                                            let qq1131 := Cash.Proof.node qq1111 qq1130
                                                                            have qq1132 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1130 qq1111) (@Cash.Proof.aj ℝ qq5 qq1110 qq1131)
                                                                            let qq1133 := Cash.Proof.node qq11 (Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq333)
                                                                            let qq1134 := Cash.Proof.node qq1113 qq1125
                                                                            let qq1135 := Cash.Proof.node qq1110 qq1131
                                                                            let qq1136 := Cash.Proof.node qq1133 qq1134
                                                                            have qq1137 := Cash.Proof.both _ _ _ _ _ _ _ qq1132 (@Cash.Proof.aj ℝ qq5 qq1133 qq1134) (@Cash.Proof.aj ℝ qq5 qq1135 qq1136)
                                                                            have qq1138 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1135 qq1136) (Cash.Proof.node qq1126 qq1077)
                                                                            have qq1139 := Cash.Proof.both _ _ _ _ _ _ _ qq1137 (@Cash.Proof.ajs ℝ qq5 qq1077 qq1126) qq1138
                                                                            have qq1140 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1090 qq1129 qq1139
                                                                            let qq1141 := Cash.Proof.node qq1050 qq1130
                                                                            have qq1142 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1050 qq1130) (@Cash.Proof.aj ℝ qq5 qq1042 qq1141)
                                                                            let qq1143 := Cash.Proof.node qq1042 qq1141
                                                                            have qq1144 := Cash.Proof.right1 _ _ _ _ _ qq1142 (@Cash.Proof.aj ℝ qq5 qq1111 qq1143)
                                                                            let qq1145 := Cash.Proof.node qq1111 qq1143
                                                                            have qq1146 := Cash.Proof.right1 _ _ _ _ _ qq1144 (@Cash.Proof.aj ℝ qq5 qq1110 qq1145)
                                                                            have qq1147 := @Cash.Proof.cLeaf ℝ qq5 qq931 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                                                            have qq1148 := @Cash.Proof.right0 ℝ _ qq1113 qq1125 qq941 Cash.Proof.z qq1125 qq1147 (@Cash.Proof.azl ℝ qq5 qq1125)
                                                                            let qq1149 := Cash.Proof.node qq1133 qq1125
                                                                            have qq1150 := @Cash.Proof.right1 ℝ _ qq1133 qq1134 qq941 qq1125 qq1149 qq1148 (@Cash.Proof.aj ℝ qq5 qq1133 qq1125)
                                                                            have qq1151 := Cash.Proof.left1 _ _ _ _ _ qq1150 (@Cash.Proof.aj ℝ qq5 qq1065 qq1149)
                                                                            let qq1152 := Cash.Proof.node qq1065 qq1149
                                                                            have qq1153 := Cash.Proof.left0 _ _ _ _ _ qq1151 (@Cash.Proof.aj ℝ qq5 qq1152 qq1002)
                                                                            have qq1154 := Cash.Proof.both _ _ _ _ _ _ _ qq1146 qq1153 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq1155 := Cash.Proof.node qq1077 qq981
                                                                            have qq1156 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq981 qq1077) (@Cash.Proof.aj ℝ qq5 qq1126 qq1155)
                                                                            let qq1157 := Cash.Proof.node qq1126 qq1155
                                                                            have qq1158 := Cash.Proof.left1 _ _ _ _ _ qq1156 (@Cash.Proof.aj ℝ qq5 qq1014 qq1157)
                                                                            have qq1159 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node (Cash.Proof.node qq1110 qq1145) (Cash.Proof.node qq1152 qq1002)) (Cash.Proof.node qq1014 qq1157)
                                                                            have qq1160 := Cash.Proof.both _ _ _ _ _ _ _ qq1154 qq1158 qq1159
                                                                            have qq1161 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq1073 qq1140 qq1160
                                                                            let qq1163 := Cash.Proof.pre (Cash.L.Lg qq118) 1 Cash.Proof.eps
                                                                            let qq1164 := Cash.Proof.pre (Cash.L.Lg qq120) 1 Cash.Proof.eps
                                                                            let qq1165 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1164
                                                                            let qq1166 := Cash.Proof.node (Cash.Proof.node qq230 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1163)) qq1165
                                                                            have qq1167 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq120
                                                                            have qq1168 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq118
                                                                            have qq1169 := @Cash.Proof.cLeaf ℝ qq5 qq1164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq1170 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1163
                                                                            have qq1171 := Cash.Proof.left0 _ _ _ _ _ qq233 (@Cash.Proof.azl ℝ qq5 qq1170)
                                                                            have qq1172 := Cash.Proof.both _ _ _ _ _ _ _ qq1171 qq1169 (@Cash.Proof.azr ℝ qq5 qq1170)
                                                                            have qq1173 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1167 qq132 qq1168 qq289 (@Cash.Proof.ajs ℝ qq5 qq1165 qq230) qq1172
                                                                            have qq1174 := @Cash.L.weaken ℝ _ qq118 1 3 rfl (Cash.L.refute _ _ qq252)
                                                                            have qq1175 := @Cash.Proof.cLeaf ℝ qq5 qq1164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1176 := @Cash.Proof.cLeaf ℝ qq5 qq229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1177 := @Cash.Proof.cLeaf ℝ qq5 qq1163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1178 := Cash.Proof.both _ _ _ _ _ _ _ qq1176 qq1177 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1179 := Cash.Proof.both _ _ _ _ _ _ _ qq1178 qq1175 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1181 := fun (qq1162 : Cash.L.D qq1166 3) => Cash.L.orClash _ _ _ _ qq1173 qq1174 (Cash.L.negD _ _ _ qq1179 qq1162)
                                                                            have qq1182 := @Cash.L.unpackD ℝ qq5 qq1166 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1181)
                                                                            have qq1183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨0, 51200000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1164) rfl
                                                                            have qq1184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨0, 51200000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq229) rfl
                                                                            have qq1185 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 51200000000, 0⟩) (⟨51200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1163) rfl
                                                                            have qq1186 := Cash.Proof.mulL _ _ _ _ _ _ qq1184 qq1185 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq1187 := Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq229
                                                                            let qq1188 := Cash.Proof.leaf ⟨51200000000, 0, 0⟩ qq1163
                                                                            let qq1189 := Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq1164
                                                                            have qq1190 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1187 qq1188) qq1189
                                                                            have qq1191 := Cash.Proof.heqMul _ _ _ qq1182 (Cash.Proof.mulL _ _ _ _ _ _ qq1186 qq1183 qq1190)
                                                                            let qq1193 := Cash.Proof.pre (Cash.L.Lg qq33) 1 Cash.Proof.eps
                                                                            let qq1194 := Cash.Proof.node qq452 (Cash.Proof.node qq1120 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1193))
                                                                            have qq1195 := @Cash.Proof.cLeaf ℝ qq5 qq1119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq1196 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1193
                                                                            have qq1197 := Cash.Proof.left0 _ _ _ _ _ qq1195 (@Cash.Proof.azl ℝ qq5 qq1196)
                                                                            have qq1198 := Cash.Proof.both _ _ _ _ _ _ _ qq1093 qq1197 (@Cash.Proof.azl ℝ qq5 qq1196)
                                                                            have qq1199 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq35) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq50)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq33) qq510 (@Cash.Proof.ajs ℝ qq5 qq1120 qq452) qq1198
                                                                            have qq1200 := @Cash.L.weaken ℝ _ qq33 1 3 rfl (Cash.L.refute _ _ qq472)
                                                                            have qq1201 := @Cash.Proof.cLeaf ℝ qq5 qq1119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1202 := @Cash.Proof.cLeaf ℝ qq5 qq1193 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1203 := @Cash.Proof.both ℝ _ qq1120 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1193) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq1119) qq1196 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1201 qq1202 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1204 := Cash.Proof.both _ _ _ _ _ _ _ qq1100 qq1203 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1206 := fun (qq1192 : Cash.L.D qq1194 3) => Cash.L.orClash _ _ _ _ qq1199 qq1200 (Cash.L.negD _ _ _ qq1204 qq1192)
                                                                            have qq1207 := @Cash.L.unpackD ℝ qq5 qq1194 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1206)
                                                                            have qq1208 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq451) rfl
                                                                            have qq1209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1119) rfl
                                                                            have qq1210 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1193) rfl
                                                                            let qq1211 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq1119
                                                                            let qq1212 := Cash.Proof.leaf ⟨256, 0, 0⟩ qq1193
                                                                            have qq1213 := Cash.Proof.mulL _ _ _ _ _ _ qq1209 qq1210 (@Cash.Proof.aj ℝ qq5 qq1211 qq1212)
                                                                            let qq1214 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq451
                                                                            have qq1215 := @Cash.Proof.aj ℝ qq5 qq1214 (Cash.Proof.node qq1211 qq1212)
                                                                            have qq1216 := Cash.Proof.heqMul _ _ _ qq1207 (Cash.Proof.mulL _ _ _ _ _ _ qq1208 qq1213 qq1215)
                                                                            have qq1219 := fun (qq1217 : Cash.L.D qq189 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq148 qq158 qq160 qq188 _ _ _ _
                                                                              (@Cash.L.topD ℝ qq5 qq147) qq163 qq182 qq1217 rfl
                                                                            have qq1220 := @Cash.L.unpackD ℝ qq5 qq189 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1219)
                                                                            have qq1221 := @Cash.Proof.hpos ℝ qq5 (⟨32000000000000, 0, 0⟩) rfl
                                                                            have qq1222 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨32000000000000, 0, 0⟩) (⟨0, 192000000000000, 0⟩) qq558 rfl
                                                                            have qq1223 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32000000000000, 0, 0⟩) (⟨32000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq185) (@Eq.refl Bool true)
                                                                            have qq1224 := @Cash.Proof.epsR ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                            have qq1225 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32000000000000, 0, 0⟩) (⟨0, 32000000000000, 0⟩) qq1224 (@Eq.refl Bool true)
                                                                            let qq1226 := Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ qq185
                                                                            have qq1227 := @Cash.Proof.aj ℝ qq5 qq1226 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1228 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1226 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1229 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq1223 qq1225 qq1227) qq1222 qq1228
                                                                            let qq1230 := Cash.Proof.node qq1212 qq1226
                                                                            have qq1231 := @Cash.Proof.aj ℝ qq5 qq1230 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1232 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1212 qq1226) qq1231
                                                                            let qq1233 := Cash.Proof.node qq1230 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1234 := Cash.Proof.left1 _ _ _ _ _ qq1232 (@Cash.Proof.aj ℝ qq5 qq1211 qq1233)
                                                                            let qq1235 := Cash.Proof.node qq1211 qq1233
                                                                            have qq1236 := Cash.Proof.left1 _ _ _ _ _ qq1234 (@Cash.Proof.aj ℝ qq5 qq1214 qq1235)
                                                                            have qq1237 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1214 qq1235) (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1238 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1216 (Cash.Proof.hmul _ _ _ _ _ qq1220 qq1221 qq1229) (Cash.Proof.right0 _ _ _ _ _ qq1236 qq1237)
                                                                            have qq1239 := @Cash.Proof.aLeaf ℝ qq5 qq333 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1240 := @Cash.Proof.cLeaf ℝ qq5 qq333 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1241 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq992)
                                                                            have qq1242 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq92) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq89) qq381 qq1239
                                                                              (Cash.Proof.left0 _ _ _ _ _ qq1240 qq1241)
                                                                            have qq1243 := @Cash.Proof.cLeaf ℝ qq5 qq992 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1244 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq333) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq992) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq333) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq992) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1240 qq1243 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1245 := Cash.L.negD _ _ 4 qq1244 (Cash.L.packD _ _ qq1242)
                                                                            have qq1246 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq333) rfl
                                                                            have qq1247 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq992) rfl
                                                                            let qq1248 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq992
                                                                            have qq1249 := Cash.Proof.mulL _ _ _ _ _ _ qq1246 qq1247 (@Cash.Proof.aj ℝ qq5 qq334 qq1248)
                                                                            have qq1250 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1249 qq1245
                                                                            have qq1251 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq334 qq1248) Cash.Proof.Kind.eq qq1250
                                                                            have qq1252 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81920000, 0⟩) (⟨0, 81920000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq333) rfl
                                                                            have qq1253 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 81920000, 0⟩) (⟨40960000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq992) rfl
                                                                            let qq1254 := Cash.Proof.leaf ⟨0, 81920000, 0⟩ qq333
                                                                            let qq1255 := Cash.Proof.leaf ⟨40960000, 0, 0⟩ qq992
                                                                            have qq1256 := Cash.Proof.mulL _ _ _ _ _ _ qq1252 qq1253 (@Cash.Proof.aj ℝ qq5 qq1254 qq1255)
                                                                            let qq1257 := Cash.Proof.node qq1230 qq1255
                                                                            have qq1258 := @Cash.Proof.aj ℝ qq5 qq1257 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1259 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1230 qq1255) qq1258
                                                                            let qq1260 := Cash.Proof.node qq1254 qq1211
                                                                            let qq1261 := Cash.Proof.node qq1257 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1262 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1211 qq1254) qq1259 (@Cash.Proof.aj ℝ qq5 qq1260 qq1261)
                                                                            let qq1263 := Cash.Proof.node qq1260 qq1261
                                                                            have qq1264 := Cash.Proof.left1 _ _ _ _ _ qq1262 (@Cash.Proof.aj ℝ qq5 qq1214 qq1263)
                                                                            have qq1265 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1214 qq1263) (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1266 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1238 (Cash.Proof.heqMul _ _ _ qq1251 qq1256) (Cash.Proof.left0 _ _ _ _ _ qq1264 qq1265)
                                                                            let qq1267 := Cash.Proof.node qq1188 qq1257
                                                                            have qq1268 := @Cash.Proof.aj ℝ qq5 qq1267 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1269 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1188 qq1257) qq1268
                                                                            let qq1270 := Cash.Proof.node qq1187 qq1260
                                                                            let qq1271 := Cash.Proof.node qq1267 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1272 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1187 qq1260) qq1269 (@Cash.Proof.aj ℝ qq5 qq1270 qq1271)
                                                                            let qq1273 := Cash.Proof.node qq1270 qq1271
                                                                            have qq1274 := Cash.Proof.right1 _ _ _ _ _ qq1272 (@Cash.Proof.aj ℝ qq5 qq1214 qq1273)
                                                                            have qq1275 := @Cash.Proof.ajs ℝ qq5 qq1189 (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1276 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1214 qq1273) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                              (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1189)
                                                                            have qq1277 := Cash.Proof.both _ _ _ _ _ _ _ qq1274 qq1275 qq1276
                                                                            have qq1278 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1191 qq1266 qq1277
                                                                            have qq1279 := @Cash.Proof.aLeaf ℝ qq5 qq995 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1280 := @Cash.Proof.cLeaf ℝ qq5 qq995 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1281 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq995) qq728 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq995) Cash.Proof.z qq728 qq1280
                                                                              (@Cash.Proof.azl ℝ qq5 qq728)
                                                                            have qq1282 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq87) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq85) qq386 qq1279 qq1281
                                                                            have qq1283 := @Cash.Proof.cLeaf ℝ qq5 qq726 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1284 := Cash.Proof.both _ _ _ _ _ _ _ qq1280 qq1283 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1285 := Cash.L.negD _ _ 4 qq1284 (Cash.L.packD _ _ qq1282)
                                                                            have qq1286 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq995) rfl
                                                                            have qq1287 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq726) rfl
                                                                            let qq1288 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq726
                                                                            have qq1289 := Cash.Proof.mulL _ _ _ _ _ _ qq1286 qq1287 (@Cash.Proof.aj ℝ qq5 qq996 qq1288)
                                                                            have qq1290 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1289 qq1285
                                                                            have qq1291 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq996 qq1288) Cash.Proof.Kind.eq qq1290
                                                                            have qq1292 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20480000, 0⟩) (⟨0, 20480000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq995) rfl
                                                                            have qq1293 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20480000, 0⟩) (⟨10240000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq726) rfl
                                                                            let qq1294 := Cash.Proof.leaf ⟨0, 20480000, 0⟩ qq995
                                                                            let qq1295 := Cash.Proof.leaf ⟨10240000, 0, 0⟩ qq726
                                                                            have qq1296 := Cash.Proof.mulL _ _ _ _ _ _ qq1292 qq1293 (@Cash.Proof.aj ℝ qq5 qq1294 qq1295)
                                                                            have qq1297 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq142
                                                                            let qq1298 := Cash.Proof.pre (Cash.L.Lg qq142) 1 Cash.Proof.eps
                                                                            have qq1299 := @Cash.Proof.aLeaf ℝ qq5 qq1298 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1300 := @Cash.Proof.cLeaf ℝ qq5 qq1298 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1301 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq827)
                                                                            have qq1302 := Cash.L.sqLinked _ _ _ _ _ _ qq1297 qq826 qq209 qq1299 (Cash.Proof.left1 _ _ _ _ _ qq1300 qq1301)
                                                                            have qq1303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000000000000, 0, 0⟩) (⟨4000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq827) rfl
                                                                            have qq1304 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4000000000000, 0, 0⟩) (⟨0, 8000000000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1298) (@Eq.refl Bool true)
                                                                            let qq1305 := Cash.Proof.leaf ⟨4000000000000, 0, 0⟩ qq827
                                                                            let qq1306 := Cash.Proof.leaf ⟨0, 8000000000000, 0⟩ qq1298
                                                                            have qq1307 := Cash.Proof.mulL _ _ _ _ _ _ qq1303 qq1304 (@Cash.Proof.aj ℝ qq5 qq1305 qq1306)
                                                                            have qq1308 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1302)) qq1307
                                                                            have qq1309 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1291 qq1296) qq1308 (@Cash.Proof.right0 ℝ _ qq1305 qq1306 _ _ _
                                                                              (@Cash.Proof.left1 ℝ _ qq1294 qq1295 qq1305 _ _ (@Cash.Proof.aj ℝ _ qq1295 qq1305) (@Cash.Proof.aj ℝ _ qq1294 _)) (@Cash.Proof.aj ℝ _ _ qq1306))
                                                                            let qq1311 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps)
                                                                            let qq1312 := Cash.Proof.pre (Cash.L.Lg qq1311) 1 Cash.Proof.eps
                                                                            let qq1313 := Cash.Proof.node qq643 (Cash.Proof.node qq645 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1312))
                                                                            have qq1314 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq1311
                                                                            let qq1315 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1312
                                                                            have qq1316 := @Cash.Proof.cLeaf ℝ qq5 qq1312 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1317 := @Cash.Proof.both ℝ _ qq645 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1312) qq980 qq1315 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq667 qq1316
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1318 := Cash.Proof.left1 _ _ _ _ _ qq1317 (@Cash.Proof.azr ℝ qq5 qq643)
                                                                            have qq1319 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1314 qq664 qq647 qq657 (@Cash.Proof.ajs ℝ qq5 qq1315 qq980) qq1318
                                                                            have qq1324 := fun (qq1322 : Cash.L.D qq970 6) => Cash.L.Product.conflict _ _ _ qq652 1 1 _ (Cash.L.packD _ _ qq649) (Cash.L.packD _ _ qq649) qq1322 rfl
                                                                            have qq1326 := fun (qq1321 : Cash.L.D qq1311 6) => Cash.L.Product.conflict _ _ _ qq654 _ _ _ (Cash.L.refute _ _ qq1324) (Cash.L.refute _ _ qq1324) qq1321 rfl
                                                                            have qq1328 := fun (qq1320 : Cash.L.D qq641 6) => Cash.L.Product.conflict _ _ _ qq657 _ 1 _ (Cash.L.refute _ _ qq1326) (Cash.L.packD _ _ qq649) qq1320 rfl
                                                                            have qq1329 := @Cash.L.weaken ℝ _ qq641 1 3 rfl (Cash.L.refute _ _ qq1328)
                                                                            have qq1330 := fun (qq1310 : Cash.L.D qq1313 3) => Cash.L.orClash _ _ _ _ qq1319 qq1329 qq1310
                                                                            have qq1331 := @Cash.L.unpackD ℝ qq5 qq1313 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1330)
                                                                            have qq1332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ qq5 qq642) rfl
                                                                            have qq1333 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ qq5 qq644) rfl
                                                                            have qq1334 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) (@Cash.Proof.epsR ℝ qq5 qq1312) (@Eq.refl Bool true)
                                                                            let qq1335 := Cash.Proof.leaf ⟨1, 0, 3⟩ qq644
                                                                            let qq1336 := Cash.Proof.leaf ⟨1, 0, 3⟩ qq1312
                                                                            have qq1337 := Cash.Proof.mulL _ _ _ _ _ _ qq1333 qq1334 (@Cash.Proof.aj ℝ qq5 qq1335 qq1336)
                                                                            let qq1338 := Cash.Proof.leaf ⟨0, 1, 3⟩ qq642
                                                                            have qq1339 := @Cash.Proof.aj ℝ qq5 qq1338 (Cash.Proof.node qq1335 qq1336)
                                                                            have qq1340 := Cash.Proof.heqMul _ _ _ qq1331 (Cash.Proof.mulL _ _ _ _ _ _ qq1332 qq1337 qq1339)
                                                                            let qq1341 := Cash.Proof.node qq1295 qq1305
                                                                            let qq1342 := Cash.Proof.node qq1335 qq1294
                                                                            let qq1343 := Cash.Proof.node qq1341 qq1336
                                                                            have qq1344 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1294 qq1335) (@Cash.Proof.aj ℝ qq5 qq1341 qq1336) (@Cash.Proof.aj ℝ qq5 qq1342 qq1343)
                                                                            let qq1345 := Cash.Proof.node qq1342 qq1343
                                                                            have qq1346 := Cash.Proof.right1 _ _ _ _ _ qq1344 (@Cash.Proof.aj ℝ qq5 qq1338 qq1345)
                                                                            have qq1347 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1338 qq1345) qq1306
                                                                            have qq1348 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1309 qq1340 (Cash.Proof.left0 _ _ _ _ _ qq1346 qq1347)
                                                                            have qq1349 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                            have qq1350 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq1349 rfl
                                                                            have qq1351 := @Cash.Proof.epsL ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                            have qq1352 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) qq1351 (@Eq.refl Bool true)
                                                                            have qq1353 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩)
                                                                              (⟨248776, 0, 0⟩) rfl
                                                                            have qq1354 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1355 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq149 qq156 (@Cash.Proof.hpos ℝ qq5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq5 (⟨15625, 0, 0⟩) rfl) qq1350 qq1352
                                                                              (Cash.Proof.left1 _ _ _ _ _ qq1353 qq1354) (@Eq.refl Bool true)
                                                                            have qq1356 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) qq558 rfl
                                                                            have qq1357 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) qq1224 rfl
                                                                            have qq1358 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                              (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1359 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1357 qq1356 qq1358) (Cash.L.packD _ _ qq1355)
                                                                            have qq1360 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq1359
                                                                            have qq1361 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨32000000000000, 0, 0⟩) (⟨0, 7960832000000000000, 17856⟩) qq558 rfl
                                                                            have qq1362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32000000000000, 0, 0⟩) (⟨32000000000000, 0, 0⟩) qq1224 rfl
                                                                            have qq1363 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1364 := Cash.Proof.hmul _ _ _ _ _ qq1360 qq1221 (Cash.Proof.mulL _ _ _ _ _ _ qq1362 qq1361 qq1363)
                                                                            let qq1365 := Cash.Proof.pre (Cash.L.Lg qq71) 1 Cash.Proof.eps
                                                                            have qq1366 := @Cash.Proof.aLeaf ℝ qq5 qq1365 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1367 := @Cash.Proof.cLeaf ℝ qq5 qq1365 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1368 := Cash.Proof.pre (Cash.L.Lg qq69) 1 Cash.Proof.eps
                                                                            let qq1369 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1368
                                                                            have qq1370 := Cash.Proof.left1 _ _ _ _ _ qq1367 (@Cash.Proof.azr ℝ qq5 qq1369)
                                                                            have qq1371 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq71) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq69) qq406 qq1366 qq1370
                                                                            have qq1372 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320000, 0, 0⟩) (⟨320000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1368) (@Eq.refl Bool true)
                                                                            have qq1373 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨320000, 0, 0⟩) (⟨0, 640000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1365) (@Eq.refl Bool true)
                                                                            let qq1374 := Cash.Proof.leaf ⟨320000, 0, 0⟩ qq1368
                                                                            let qq1375 := Cash.Proof.leaf ⟨0, 640000, 0⟩ qq1365
                                                                            have qq1376 := Cash.Proof.mulL _ _ _ _ _ _ qq1372 qq1373 (@Cash.Proof.aj ℝ qq5 qq1374 qq1375)
                                                                            have qq1377 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1371)) qq1376
                                                                            have qq1378 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq1364 qq1377 (@Cash.Proof.both ℝ _ _ _ qq1374 qq1375 _ _ _ (@Cash.Proof.aj ℝ _ _ qq1374)
                                                                              (@Cash.Proof.aj ℝ _ _ qq1375) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq1379 := Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1374
                                                                            let qq1380 := Cash.Proof.node qq1343 qq1379
                                                                            have qq1381 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1343 qq1379) (@Cash.Proof.aj ℝ qq5 qq1342 qq1380)
                                                                            let qq1382 := Cash.Proof.node qq1342 qq1380
                                                                            have qq1383 := Cash.Proof.left1 _ _ _ _ _ qq1381 (@Cash.Proof.aj ℝ qq5 qq1338 qq1382)
                                                                            let qq1384 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1375
                                                                            have qq1385 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1338 qq1382) (Cash.Proof.node qq1384 qq1306)
                                                                            have qq1386 := Cash.Proof.both _ _ _ _ _ _ _ qq1383 (@Cash.Proof.ajs ℝ qq5 qq1306 qq1384) qq1385
                                                                            have qq1387 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq1348 qq1378 qq1386
                                                                            have qq1388 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 32000000000000, 0⟩)
                                                                              (⟨32000000000000, 0, 0⟩) rfl
                                                                            have qq1389 := Cash.Proof.right0 _ _ _ _ _ qq1388 (@Cash.Proof.azl ℝ qq5 qq1374)
                                                                            have qq1390 := Cash.Proof.right1 _ _ _ _ _ qq1389 (@Cash.Proof.aj ℝ qq5 qq1343 qq1374)
                                                                            let qq1391 := Cash.Proof.node qq1343 qq1374
                                                                            have qq1392 := Cash.Proof.left1 _ _ _ _ _ qq1390 (@Cash.Proof.aj ℝ qq5 qq1267 qq1391)
                                                                            let qq1393 := Cash.Proof.node qq1294 qq1187
                                                                            have qq1394 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1187 qq1294) (@Cash.Proof.aj ℝ qq5 qq1335 qq1393)
                                                                            let qq1395 := Cash.Proof.node qq1335 qq1393
                                                                            have qq1396 := Cash.Proof.left0 _ _ _ _ _ qq1394 (@Cash.Proof.aj ℝ qq5 qq1395 qq1260)
                                                                            let qq1397 := Cash.Proof.node qq1395 qq1260
                                                                            let qq1398 := Cash.Proof.node qq1267 qq1391
                                                                            have qq1399 := Cash.Proof.both _ _ _ _ _ _ _ qq1396 qq1392 (@Cash.Proof.aj ℝ qq5 qq1397 qq1398)
                                                                            let qq1400 := Cash.Proof.node qq1214 qq1338
                                                                            let qq1401 := Cash.Proof.node qq1397 qq1398
                                                                            have qq1402 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1214 qq1338) qq1399 (@Cash.Proof.aj ℝ qq5 qq1400 qq1401)
                                                                            have qq1403 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 192000000000000, 0⟩)
                                                                              (⟨0, 7960832000000000000, 17856⟩) (⟨0, 11389376000000000000, 17856⟩) rfl
                                                                            let qq1404 := Cash.Proof.node qq1375 qq1189
                                                                            have qq1405 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 11389376000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1404
                                                                            have qq1406 := Cash.Proof.both _ _ _ _ _ _ _ qq1403 (@Cash.Proof.ajs ℝ qq5 qq1189 qq1375) qq1405
                                                                            let qq1407 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 11389376000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1404
                                                                            have qq1408 := Cash.Proof.right0 _ _ _ _ _ qq1406 (@Cash.Proof.aj ℝ qq5 qq1407 qq1306)
                                                                            have qq1409 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1400 qq1401) (Cash.Proof.node qq1407 qq1306)
                                                                            have qq1410 := Cash.Proof.both _ _ _ _ _ _ _ qq1402 qq1408 qq1409
                                                                            have qq1411 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq1278 qq1387 qq1410
                                                                            have qq1412 := @Cash.Proof.aLeaf ℝ qq5 qq644 (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨5, 0, 3⟩) rfl
                                                                            let qq1413 := Cash.Proof.leaf ⟨5, 0, 3⟩ qq644
                                                                            have qq1414 := Cash.Proof.left1 _ _ _ _ _ qq1412 (@Cash.Proof.aj ℝ qq5 qq985 qq1413)
                                                                            have qq1415 := @Cash.Proof.cLeaf ℝ qq5 qq995 (⟨20480000, 0, 0⟩) (⟨0, 20480000, 0⟩) rfl
                                                                            have qq1416 := @Cash.Proof.aLeaf ℝ qq5 qq229 (⟨897600000000, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨846400000000, 0, 0⟩) rfl
                                                                            let qq1417 := Cash.Proof.leaf ⟨846400000000, 0, 0⟩ qq229
                                                                            have qq1418 := Cash.Proof.left0 _ _ _ _ _ qq1416 (@Cash.Proof.aj ℝ qq5 qq1417 qq1043)
                                                                            let qq1419 := Cash.Proof.node qq1417 qq1043
                                                                            have qq1420 := Cash.Proof.both _ _ _ _ _ _ _ qq1415 qq1418 (@Cash.Proof.azl ℝ qq5 qq1419)
                                                                            let qq1421 := Cash.Proof.node qq985 qq1413
                                                                            have qq1422 := Cash.Proof.both _ _ _ _ _ _ _ qq1414 qq1420 (@Cash.Proof.aj ℝ qq5 qq1421 qq1419)
                                                                            have qq1423 := @Cash.Proof.cLeaf ℝ qq5 qq1119 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                                                            have qq1424 := @Cash.Proof.aLeaf ℝ qq5 qq333 (⟨100000000, 0, 0⟩) (⟨0, 81920000, 0⟩) (⟨18080000, 0, 0⟩) rfl
                                                                            let qq1425 := Cash.Proof.leaf ⟨18080000, 0, 0⟩ qq333
                                                                            have qq1426 := Cash.Proof.left1 _ _ _ _ _ qq1424 (@Cash.Proof.aj ℝ qq5 qq11 qq1425)
                                                                            let qq1427 := Cash.Proof.node qq11 qq1425
                                                                            have qq1428 := Cash.Proof.both _ _ _ _ _ _ _ qq1426 qq1423 (@Cash.Proof.azr ℝ qq5 qq1427)
                                                                            let qq1429 := Cash.Proof.node qq1421 qq1419
                                                                            have qq1430 := Cash.Proof.both _ _ _ _ _ _ _ qq1422 qq1428 (@Cash.Proof.aj ℝ qq5 qq1429 qq1427)
                                                                            have qq1431 := @Cash.Proof.cLeaf ℝ qq5 qq992 (⟨0, 40960000, 0⟩) (⟨40960000, 0, 0⟩) rfl
                                                                            have qq1432 := @Cash.Proof.right1 ℝ _ qq1230 qq1255 qq1002 Cash.Proof.z qq1230 qq1431 (@Cash.Proof.azr ℝ qq5 qq1230)
                                                                            let qq1433 := Cash.Proof.node qq1188 qq1230
                                                                            have qq1434 := @Cash.Proof.right1 ℝ _ qq1188 qq1257 qq1002 qq1230 qq1433 qq1432 (@Cash.Proof.aj ℝ qq5 qq1188 qq1230)
                                                                            have qq1435 := Cash.Proof.right0 _ _ _ _ _ qq1434 (@Cash.Proof.aj ℝ qq5 qq1433 qq1391)
                                                                            have qq1436 := Cash.Proof.both _ _ _ _ _ _ _ qq1430 qq1435 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1437 := @Cash.Proof.aLeaf ℝ qq5 qq451 (⟨0, 16, 0⟩) (⟨0, 256, 0⟩) (⟨0, 272, 0⟩) rfl
                                                                            let qq1438 := Cash.Proof.node qq1338 qq1111
                                                                            have qq1439 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1111 qq1338) (@Cash.Proof.aj ℝ qq5 qq1438 qq1143)
                                                                            let qq1440 := Cash.Proof.leaf ⟨0, 272, 0⟩ qq451
                                                                            let qq1441 := Cash.Proof.node qq1438 qq1143
                                                                            have qq1442 := Cash.Proof.both _ _ _ _ _ _ _ qq1437 qq1439 (@Cash.Proof.aj ℝ qq5 qq1440 qq1441)
                                                                            let qq1443 := Cash.Proof.node qq1440 qq1441
                                                                            let qq1444 := Cash.Proof.node (Cash.Proof.node qq1429 qq1427) (Cash.Proof.node qq1433 qq1391)
                                                                            have qq1445 := Cash.Proof.both _ _ _ _ _ _ _ qq1442 qq1436 (@Cash.Proof.aj ℝ qq5 qq1443 qq1444)
                                                                            let qq1446 := Cash.Proof.node qq1306 qq1126
                                                                            have qq1447 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1126 qq1306) (@Cash.Proof.aj ℝ qq5 qq1446 qq1155)
                                                                            let qq1448 := Cash.Proof.node qq1407 qq1014
                                                                            let qq1449 := Cash.Proof.node qq1446 qq1155
                                                                            have qq1450 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1014 qq1407) qq1447 (@Cash.Proof.aj ℝ qq5 qq1448 qq1449)
                                                                            have qq1451 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1443 qq1444) (Cash.Proof.node qq1448 qq1449)
                                                                            have qq1452 := Cash.Proof.both _ _ _ _ _ _ _ qq1445 qq1450 qq1451
                                                                            have qq1453 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq1161 qq1411 qq1452
                                                                            have qq1454 := @Cash.Proof.cLeaf ℝ qq5 qq764 (⟨1600000000, 0, 0⟩) (⟨0, 1600000000, 0⟩) rfl
                                                                            have qq1455 := @Cash.Proof.cLeaf ℝ qq5 qq227 (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) rfl
                                                                            have qq1456 := @Cash.Proof.cLeaf ℝ qq5 qq331 (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) rfl
                                                                            have qq1457 := @Cash.Proof.left0 ℝ _ qq850 qq863 qq1130 Cash.Proof.z qq863 qq1456 (@Cash.Proof.azl ℝ qq5 qq863)
                                                                            have qq1458 := @Cash.Proof.both ℝ _ qq816 qq869 qq1050 qq1130 Cash.Proof.z qq863 qq863 qq1455 qq1457 (@Cash.Proof.azl ℝ qq5 qq863)
                                                                            have qq1459 := @Cash.Proof.both ℝ _ qq781 qq884 qq1042 qq1141 Cash.Proof.z qq863 qq863 qq1454 qq1458 (@Cash.Proof.azl ℝ qq5 qq863)
                                                                            have qq1460 := @Cash.Proof.cLeaf ℝ qq5 qq642 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                                                            have qq1461 := @Cash.Proof.left1 ℝ _ qq636 qq674 qq1338 Cash.Proof.z qq636 qq1460 (@Cash.Proof.azr ℝ qq5 qq636)
                                                                            have qq1462 := @Cash.Proof.cLeaf ℝ qq5 qq682 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                                                            have qq1463 := @Cash.Proof.left0 ℝ _ qq688 qq712 qq1111 Cash.Proof.z qq712 qq1462 (@Cash.Proof.azl ℝ qq5 qq712)
                                                                            let qq1464 := Cash.Proof.node qq636 qq712
                                                                            have qq1465 := @Cash.Proof.both ℝ _ qq752 qq908 qq1338 qq1111 qq636 qq712 qq1464 qq1461 qq1463 (@Cash.Proof.aj ℝ qq5 qq636 qq712)
                                                                            have qq1466 := Cash.Proof.both _ _ _ _ _ _ _ qq1465 qq1459 (@Cash.Proof.aj ℝ qq5 qq1464 qq863)
                                                                            have qq1467 := @Cash.Proof.aLeaf ℝ qq5 qq451 (⟨10000, 0, 0⟩) (⟨0, 272, 0⟩) (⟨9728, 0, 0⟩) rfl
                                                                            let qq1468 := Cash.Proof.leaf ⟨9728, 0, 0⟩ qq451
                                                                            have qq1469 := Cash.Proof.left1 _ _ _ _ _ qq1467 (@Cash.Proof.aj ℝ qq5 qq616 qq1468)
                                                                            let qq1470 := Cash.Proof.node qq616 qq1468
                                                                            have qq1471 := Cash.Proof.left0 _ _ _ _ _ qq1469 (@Cash.Proof.aj ℝ qq5 qq1470 qq610)
                                                                            have qq1472 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1470 qq610) (Cash.Proof.node qq1464 qq863)
                                                                            have qq1473 := Cash.Proof.both _ _ _ _ _ _ _ qq1471 qq1466 qq1472
                                                                            have qq1474 := @Cash.Proof.aLeaf ℝ qq5 qq644 (⟨0, 1, 3⟩) (⟨5, 0, 3⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1475 := Cash.Proof.right1 _ _ _ _ _ qq1474 (@Cash.Proof.aj ℝ qq5 qq985 qq980)
                                                                            have qq1476 := @Cash.Proof.aLeaf ℝ qq5 qq229 (⟨0, 1600000000, 0⟩) (⟨846400000000, 0, 0⟩) (⟨844800000000, 0, 0⟩) rfl
                                                                            have qq1477 := @Cash.Proof.cLeaf ℝ qq5 qq569 (⟨0, 800000000, 0⟩) (⟨800000000, 0, 0⟩) rfl
                                                                            let qq1478 := Cash.Proof.leaf ⟨844800000000, 0, 0⟩ qq229
                                                                            have qq1479 := Cash.Proof.both _ _ _ _ _ _ _ qq1476 qq1477 (@Cash.Proof.azr ℝ qq5 qq1478)
                                                                            have qq1480 := Cash.Proof.both _ _ _ _ _ _ _ qq1475 qq1479 (@Cash.Proof.aj ℝ qq5 qq986 qq1478)
                                                                            have qq1481 := @Cash.Proof.aLeaf ℝ qq5 qq333 (⟨0, 17920000, 0⟩) (⟨18080000, 0, 0⟩) (⟨160000, 0, 0⟩) rfl
                                                                            let qq1482 := Cash.Proof.leaf ⟨160000, 0, 0⟩ qq333
                                                                            have qq1483 := Cash.Proof.right1 _ _ _ _ _ qq1481 (@Cash.Proof.aj ℝ qq5 qq11 qq1482)
                                                                            have qq1484 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq986 qq1478) (Cash.Proof.node qq11 qq1482)
                                                                            have qq1485 := Cash.Proof.both _ _ _ _ _ _ _ qq1480 qq1483 qq1484
                                                                            have qq1486 := @Cash.Proof.cLeaf ℝ qq5 qq726 (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
                                                                            have qq1487 := @Cash.Proof.cLeaf ℝ qq5 qq827 (⟨0, 4000000000000, 0⟩) (⟨4000000000000, 0, 0⟩) rfl
                                                                            have qq1488 := @Cash.Proof.both ℝ _ qq741 qq834 qq1295 qq1305 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1486 qq1487 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1489 := @Cash.Proof.right0 ℝ _ qq1341 qq1336 qq894 Cash.Proof.z qq1336 qq1488 (@Cash.Proof.azl ℝ qq5 qq1336)
                                                                            have qq1490 := @Cash.Proof.right0 ℝ _ qq1343 qq1374 qq894 qq1336 (Cash.Proof.node qq1336 qq1374) qq1489 (@Cash.Proof.aj ℝ qq5 qq1336 qq1374)
                                                                            have qq1491 := @Cash.Proof.aj ℝ qq5 qq1433 (Cash.Proof.node qq1336 qq1374)
                                                                            have qq1492 := Cash.Proof.both _ _ _ _ _ _ _ qq1485 (Cash.Proof.right1 _ _ _ _ _ qq1490 qq1491) (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1493 := Cash.Proof.both _ _ _ _ _ _ _ qq1473 qq1492 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1494 := @Cash.Proof.aLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                              (⟨0, 789451385635968000000000000, 17856⟩) (⟨0, 11389376000000000000, 17856⟩) (⟨0, 789451397025344000000000000, 17856⟩) rfl
                                                                            have qq1495 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 789451397025344000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1404
                                                                            let qq1496 := Cash.Proof.node qq590 qq1014
                                                                            have qq1497 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq590 qq1014) (@Cash.Proof.aj ℝ qq5 qq1496 qq901)
                                                                            let qq1498 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 789451397025344000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1404
                                                                            let qq1499 := Cash.Proof.node qq1496 qq901
                                                                            have qq1500 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1494 qq1495) qq1497 (@Cash.Proof.aj ℝ qq5 qq1498 qq1499)
                                                                            let qq1501 := Cash.Proof.node qq899 qq1126
                                                                            have qq1502 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq899 qq1126) (@Cash.Proof.aj ℝ qq5 qq1306 qq1501)
                                                                            let qq1503 := Cash.Proof.node qq1306 qq1501
                                                                            let qq1504 := Cash.Proof.node qq1155 qq876
                                                                            have qq1505 := Cash.Proof.both _ _ _ _ _ _ _ qq1502 (@Cash.Proof.ajs ℝ qq5 qq876 qq1155) (@Cash.Proof.aj ℝ qq5 qq1503 qq1504)
                                                                            have qq1506 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1498 qq1499) (Cash.Proof.node qq1503 qq1504)
                                                                            have qq1507 := Cash.Proof.both _ _ _ _ _ _ _ qq1500 qq1505 qq1506
                                                                            have qq1508 := Cash.Proof.both _ _ _ _ _ _ _ qq1493 qq1507 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1510 := @Cash.Proof.hpos ℝ qq5 (⟨50000000, 0, 34657358⟩) rfl
                                                                            have qq1511 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                            have qq1512 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq1513 := Cash.L.log2Lower _ _ qq149 (Cash.Proof.left0 _ _ _ _ _ qq1511 qq1512)
                                                                            have qq1514 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1515 := Cash.Proof.both _ _ _ _ _ _ _ qq1511 qq1514 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1516 := Cash.L.negD _ _ 1 qq1515 (Cash.L.packD _ _ qq1513)
                                                                            have qq1517 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq1518 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq558 rfl
                                                                            have qq1519 := Cash.Proof.mulL _ _ _ _ _ _ qq1517 qq1518 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1520 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                              (⟨50000000, 0, 34657358⟩) rfl
                                                                            have qq1521 := Cash.Proof.both _ _ _ _ _ _ _ qq175 qq1520 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1522 := Cash.L.negD _ _ _ qq1521 (Cash.L.posScaleD _ _ _ 2 qq1510 qq1519 qq1516)
                                                                            have qq1523 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                              (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq1522
                                                                            have qq1524 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨547206009595177582129920000, 0, 17856⟩) (⟨0, 547206009595177582129920000, 17856⟩)
                                                                              (@Cash.Proof.epsL ℝ qq5 Cash.Proof.eps) rfl
                                                                            have qq1525 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨547206009595177582129920000, 0, 17856⟩) (⟨789451397025344000000000000, 0, 17856⟩) qq558 rfl
                                                                            have qq1526 := Cash.Proof.mulL _ _ _ _ _ _ qq1524 qq1525 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq1527 := Cash.Proof.pre (Cash.L.Lg qq31) 1 Cash.Proof.eps
                                                                            have qq1528 := @Cash.Proof.aLeaf ℝ qq5 qq1527 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1529 := @Cash.Proof.cLeaf ℝ qq5 qq1527 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1530 := Cash.Proof.pre (Cash.L.Lg qq29) 1 Cash.Proof.eps
                                                                            let qq1531 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1530
                                                                            have qq1532 := Cash.Proof.left1 _ _ _ _ _ qq1529 (@Cash.Proof.azr ℝ qq5 qq1531)
                                                                            have qq1533 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq31) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq29) qq515 qq1528 qq1532
                                                                            have qq1534 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1530) (@Eq.refl Bool true)
                                                                            have qq1535 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1527) (@Eq.refl Bool true)
                                                                            let qq1536 := Cash.Proof.leaf ⟨64, 0, 0⟩ qq1530
                                                                            let qq1537 := Cash.Proof.leaf ⟨0, 128, 0⟩ qq1527
                                                                            have qq1538 := Cash.Proof.mulL _ _ _ _ _ _ qq1534 qq1535 (@Cash.Proof.aj ℝ qq5 qq1536 qq1537)
                                                                            have qq1539 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1533)) qq1538
                                                                            have qq1540 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1523 qq563 qq1526) qq1539 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                              (@Cash.Proof.right0 ℝ _ qq1536 qq1537 _ _ _ (@Cash.Proof.aj ℝ _ _ qq1536) (@Cash.Proof.aj ℝ _ _ qq1537)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq1541 := Cash.Proof.pre (Cash.L.Lg qq61) 1 Cash.Proof.eps
                                                                            have qq1542 := @Cash.Proof.aLeaf ℝ qq5 qq1541 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1543 := @Cash.Proof.cLeaf ℝ qq5 qq1541 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1544 := Cash.Proof.pre (Cash.L.Lg qq59) 1 Cash.Proof.eps
                                                                            let qq1545 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1544
                                                                            have qq1546 := Cash.Proof.left1 _ _ _ _ _ qq1543 (@Cash.Proof.azr ℝ qq5 qq1545)
                                                                            have qq1547 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq61) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq59) qq419 qq1542 qq1546
                                                                            have qq1548 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20000, 0, 0⟩) (⟨20000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1544) (@Eq.refl Bool true)
                                                                            have qq1549 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20000, 0, 0⟩) (⟨0, 40000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1541) (@Eq.refl Bool true)
                                                                            let qq1550 := Cash.Proof.leaf ⟨20000, 0, 0⟩ qq1544
                                                                            let qq1551 := Cash.Proof.leaf ⟨0, 40000, 0⟩ qq1541
                                                                            have qq1552 := Cash.Proof.mulL _ _ _ _ _ _ qq1548 qq1549 (@Cash.Proof.aj ℝ qq5 qq1550 qq1551)
                                                                            have qq1553 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1547)) qq1552
                                                                            have qq1554 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq128
                                                                            have qq1555 := @Cash.Proof.aLeaf ℝ qq5 qq229 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1556 := @Cash.Proof.cLeaf ℝ qq5 qq229 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1557 := Cash.Proof.pre (Cash.L.Lg qq128) 1 Cash.Proof.eps
                                                                            let qq1558 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1557
                                                                            have qq1559 := Cash.Proof.left0 _ _ _ _ _ qq1556 (@Cash.Proof.azl ℝ qq5 qq1558)
                                                                            have qq1560 := Cash.L.sqLinked _ _ _ _ _ _ qq132 qq1554 qq277 qq1555 qq1559
                                                                            have qq1561 := @Cash.Proof.cLeaf ℝ qq5 qq1557 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1562 := Cash.Proof.both _ _ _ _ _ _ _ qq1556 qq1561 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1563 := Cash.L.negD _ _ 4 qq1562 (Cash.L.packD _ _ qq1560)
                                                                            have qq1564 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq229) rfl
                                                                            have qq1565 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1557) rfl
                                                                            have qq1566 := Cash.Proof.mulL _ _ _ _ _ _ qq1564 qq1565 (@Cash.Proof.aj ℝ _ qq230 _)
                                                                            have qq1567 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1566 qq1563
                                                                            have qq1568 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq230 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1557)) Cash.Proof.Kind.eq qq1567
                                                                            have qq1569 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 819200000000, 0⟩) (⟨0, 819200000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq229) rfl
                                                                            have qq1570 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 819200000000, 0⟩) (⟨409600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1557) rfl
                                                                            have qq1571 := Cash.Proof.mulL _ _ _ _ _ _ qq1569 qq1570 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1572 := Cash.Proof.hadd _ _ _ _ _ qq1553 (Cash.Proof.heqMul _ _ _ qq1568 qq1571) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ qq1550 qq1551 _ _ _
                                                                              (@Cash.Proof.aj ℝ _ qq1550 _) (@Cash.Proof.aj ℝ _ _ qq1551)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq1573 := Cash.Proof.leaf ⟨0, 819200000000, 0⟩ qq229
                                                                            have qq1574 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) qq1573
                                                                            let qq1575 := Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1536
                                                                            let qq1576 := Cash.Proof.node qq1550 (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq1557)
                                                                            let qq1577 := Cash.Proof.node qq1575 qq1576
                                                                            have qq1578 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1575 qq1576) (@Cash.Proof.aj ℝ qq5 qq1577 qq1537)
                                                                            let qq1579 := Cash.Proof.node qq1577 qq1537
                                                                            have qq1580 := Cash.Proof.right0 _ _ _ _ _ qq1578 (@Cash.Proof.aj ℝ qq5 qq1579 qq1551)
                                                                            have qq1581 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) qq1573)
                                                                              (Cash.Proof.node qq1579 qq1551)
                                                                            have qq1582 := Cash.Proof.both _ _ _ _ _ _ _ qq1574 qq1580 qq1581
                                                                            have qq1583 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1540 qq1572 qq1582
                                                                            have qq1584 := @Cash.Proof.aLeaf ℝ qq5 qq1193 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1585 := @Cash.Proof.cLeaf ℝ qq5 qq1193 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1586 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1527)
                                                                            have qq1587 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq33) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq31) qq513 qq1584
                                                                              (Cash.Proof.left0 _ _ _ _ _ qq1585 qq1586)
                                                                            have qq1588 := @Cash.Proof.cLeaf ℝ qq5 qq1527 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1589 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1193) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1527) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1193) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq1527) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1585 qq1588 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1590 := Cash.L.negD _ _ 4 qq1589 (Cash.L.packD _ _ qq1587)
                                                                            have qq1591 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1193) rfl
                                                                            have qq1592 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1527) rfl
                                                                            let qq1593 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1527
                                                                            have qq1594 := Cash.Proof.mulL _ _ _ _ _ _ qq1591 qq1592 (@Cash.Proof.aj ℝ qq5 qq1196 qq1593)
                                                                            have qq1595 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1594 qq1590
                                                                            have qq1596 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq1196 qq1593) Cash.Proof.Kind.eq qq1595
                                                                            have qq1597 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1193) rfl
                                                                            have qq1598 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1527) rfl
                                                                            let qq1599 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq1193
                                                                            have qq1600 := @Cash.Proof.aj ℝ qq5 qq1599 (Cash.Proof.leaf ⟨128, 0, 0⟩ qq1527)
                                                                            have qq1601 := Cash.Proof.heqMul _ _ _ qq1596 (Cash.Proof.mulL _ _ _ _ _ _ qq1597 qq1598 qq1600)
                                                                            have qq1602 := @Cash.Proof.aLeaf ℝ qq5 qq706 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1603 := @Cash.Proof.cLeaf ℝ qq5 qq706 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1604 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1365)
                                                                            have qq1605 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq73) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq71) qq403 qq1602
                                                                              (Cash.Proof.left0 _ _ _ _ _ qq1603 qq1604)
                                                                            have qq1606 := @Cash.Proof.cLeaf ℝ qq5 qq1365 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1607 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq706) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1365) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq706) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq1365) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1603 qq1606 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1608 := Cash.L.negD _ _ 4 qq1607 (Cash.L.packD _ _ qq1605)
                                                                            have qq1609 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq706) rfl
                                                                            have qq1610 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1365) rfl
                                                                            let qq1611 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1365
                                                                            have qq1612 := Cash.Proof.mulL _ _ _ _ _ _ qq1609 qq1610 (@Cash.Proof.aj ℝ qq5 qq707 qq1611)
                                                                            have qq1613 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1612 qq1608
                                                                            have qq1614 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq707 qq1611) Cash.Proof.Kind.eq qq1613
                                                                            have qq1615 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280000, 0⟩) (⟨0, 1280000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq706) rfl
                                                                            have qq1616 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1280000, 0⟩) (⟨640000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1365) rfl
                                                                            let qq1617 := Cash.Proof.leaf ⟨0, 1280000, 0⟩ qq706
                                                                            let qq1618 := Cash.Proof.leaf ⟨640000, 0, 0⟩ qq1365
                                                                            have qq1619 := Cash.Proof.mulL _ _ _ _ _ _ qq1615 qq1616 (@Cash.Proof.aj ℝ qq5 qq1617 qq1618)
                                                                            have qq1620 := Cash.Proof.hadd _ _ _ _ _ qq1601 (Cash.Proof.heqMul _ _ _ qq1614 qq1619) (@Cash.Proof.both ℝ _ qq1599 _ qq1617 qq1618 _ _ _
                                                                              (@Cash.Proof.ajs ℝ _ qq1599 qq1617) (@Cash.Proof.aj ℝ _ _ qq1618) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1621 := @Cash.Proof.aLeaf ℝ qq5 qq945 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1622 := @Cash.Proof.cLeaf ℝ qq5 qq945 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1623 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq945) qq1165 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq945) Cash.Proof.z qq1165 qq1622
                                                                              (@Cash.Proof.azl ℝ qq5 qq1165)
                                                                            have qq1624 := Cash.L.sqLinked _ _ _ _ _ _ qq950 qq1167 qq287 qq1621 qq1623
                                                                            have qq1625 := Cash.Proof.both _ _ _ _ _ _ _ qq1622 qq1175 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1626 := Cash.L.negD _ _ 4 qq1625 (Cash.L.packD _ _ qq1624)
                                                                            have qq1627 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq945) rfl
                                                                            have qq1628 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1164) rfl
                                                                            let qq1629 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1164
                                                                            have qq1630 := Cash.Proof.mulL _ _ _ _ _ _ qq1627 qq1628 (@Cash.Proof.aj ℝ qq5 qq946 qq1629)
                                                                            have qq1631 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1630 qq1626
                                                                            have qq1632 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq946 qq1629) Cash.Proof.Kind.eq qq1631
                                                                            have qq1633 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 102400000000, 0⟩) (⟨0, 102400000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq945) rfl
                                                                            have qq1634 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 102400000000, 0⟩) (⟨51200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1164) rfl
                                                                            let qq1635 := Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq945
                                                                            let qq1636 := Cash.Proof.leaf ⟨51200000000, 0, 0⟩ qq1164
                                                                            have qq1637 := Cash.Proof.mulL _ _ _ _ _ _ qq1633 qq1634 (@Cash.Proof.aj ℝ qq5 qq1635 qq1636)
                                                                            let qq1638 := Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps
                                                                            have qq1639 := @Cash.Proof.aLeaf ℝ qq5 qq1638 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1640 := @Cash.Proof.cLeaf ℝ qq5 qq1638 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1641 := Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps
                                                                            let qq1642 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1641
                                                                            have qq1643 := Cash.Proof.left1 _ _ _ _ _ qq1640 (@Cash.Proof.azr ℝ qq5 qq1642)
                                                                            have qq1644 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq47) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq45) qq495 qq1639 qq1643
                                                                            have qq1645 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1641) (@Eq.refl Bool true)
                                                                            have qq1646 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1638) (@Eq.refl Bool true)
                                                                            let qq1647 := Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1641
                                                                            let qq1648 := Cash.Proof.leaf ⟨0, 4096, 0⟩ qq1638
                                                                            have qq1649 := Cash.Proof.mulL _ _ _ _ _ _ qq1645 qq1646 (@Cash.Proof.aj ℝ qq5 qq1647 qq1648)
                                                                            have qq1650 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1644)) qq1649
                                                                            have qq1651 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1632 qq1637) qq1650 (@Cash.Proof.left1 ℝ _ qq1635 qq1636 _ _ _
                                                                              (@Cash.Proof.right0 ℝ _ qq1647 qq1648 qq1636 _ _ (@Cash.Proof.aj ℝ _ qq1636 qq1647) (@Cash.Proof.aj ℝ _ _ qq1648)) (@Cash.Proof.aj ℝ _ qq1635 _))
                                                                            have qq1652 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1620 qq1651 (@Cash.Proof.both ℝ _ _ _ qq1635 _ _ _ _
                                                                              (@Cash.Proof.left1 ℝ _ qq1617 qq1599 qq1635 _ _ (@Cash.Proof.ajs ℝ _ qq1599 qq1635) (@Cash.Proof.aj ℝ _ qq1617 _)) (@Cash.Proof.right0 ℝ _ _ qq1648 _ _ _
                                                                              (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ qq1648)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1653 := @Cash.Proof.cLeaf ℝ qq5 qq1527 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                                                            have qq1654 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨128, 0, 0⟩ qq1527) qq1618 qq1537 Cash.Proof.z qq1618 qq1653 (@Cash.Proof.azl ℝ qq5 qq1618)
                                                                            let qq1655 := Cash.Proof.node qq1636 qq1647
                                                                            have qq1656 := Cash.Proof.right0 _ _ _ _ _ qq1654 (@Cash.Proof.aj ℝ qq5 qq1618 qq1655)
                                                                            let qq1657 := Cash.Proof.node qq1618 qq1655
                                                                            have qq1658 := Cash.Proof.left1 _ _ _ _ _ qq1656 (@Cash.Proof.aj ℝ qq5 qq1577 qq1657)
                                                                            let qq1659 := Cash.Proof.node qq1577 qq1657
                                                                            let qq1660 := Cash.Proof.node qq1551 qq1648
                                                                            have qq1661 := Cash.Proof.both _ _ _ _ _ _ _ qq1658 (@Cash.Proof.aj ℝ qq5 qq1551 qq1648) (@Cash.Proof.aj ℝ qq5 qq1659 qq1660)
                                                                            have qq1662 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) qq1617
                                                                            let qq1663 := Cash.Proof.node qq1635 qq1573
                                                                            have qq1664 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1573 qq1635) (@Cash.Proof.aj ℝ qq5 qq1663 qq1599)
                                                                            let qq1665 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) qq1617
                                                                            let qq1666 := Cash.Proof.node qq1663 qq1599
                                                                            have qq1667 := Cash.Proof.both _ _ _ _ _ _ _ qq1662 qq1664 (@Cash.Proof.aj ℝ qq5 qq1665 qq1666)
                                                                            have qq1668 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1665 qq1666) (Cash.Proof.node qq1659 qq1660)
                                                                            have qq1669 := Cash.Proof.both _ _ _ _ _ _ _ qq1667 qq1661 qq1668
                                                                            have qq1670 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1583 qq1652 qq1669
                                                                            have qq1673 := fun (qq1671 : Cash.L.D qq440 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq53)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq57) qq434 qq439 _ _ 5 _ (@Cash.L.topD ℝ qq5 qq53) (Cash.L.refute _ _ qq378) qq433 qq1671 rfl
                                                                            have qq1674 := @Cash.L.unpackD ℝ qq5 qq440 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1673)
                                                                            have qq1675 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq437) rfl
                                                                            have qq1676 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq435) rfl
                                                                            have qq1677 := Cash.Proof.mulL _ _ _ _ _ _ qq1675 qq1676 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1678 := Cash.Proof.hmul _ _ _ _ _ qq1674 (@Cash.Proof.hpos ℝ qq5 (⟨10000, 0, 0⟩) rfl) qq1677
                                                                            have qq1679 := @Cash.Proof.aLeaf ℝ qq5 qq1557 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1680 := @Cash.Proof.cLeaf ℝ qq5 qq1557 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1681 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1006)
                                                                            have qq1682 := Cash.L.sqLinked _ _ _ _ _ _ qq1554 qq1005 qq279 qq1679 (Cash.Proof.left0 _ _ _ _ _ qq1680 qq1681)
                                                                            have qq1683 := @Cash.Proof.cLeaf ℝ qq5 qq1006 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1684 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1557) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1006) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1557) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq1006) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1680 qq1683 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1685 := Cash.L.negD _ _ 4 qq1684 (Cash.L.packD _ _ qq1682)
                                                                            have qq1686 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1557) rfl
                                                                            have qq1687 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1006) rfl
                                                                            let qq1688 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1006
                                                                            have qq1689 := Cash.Proof.mulL _ _ _ _ _ _ qq1686 qq1687 (@Cash.Proof.aj ℝ qq5 qq1558 qq1688)
                                                                            have qq1690 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1689 qq1685
                                                                            have qq1691 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq1558 qq1688) Cash.Proof.Kind.eq qq1690
                                                                            have qq1692 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 409600000000, 0⟩) (⟨0, 409600000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1557) rfl
                                                                            have qq1693 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 409600000000, 0⟩) (⟨204800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1006) rfl
                                                                            let qq1694 := Cash.Proof.leaf ⟨0, 409600000000, 0⟩ qq1557
                                                                            let qq1695 := Cash.Proof.leaf ⟨204800000000, 0, 0⟩ qq1006
                                                                            have qq1696 := Cash.Proof.mulL _ _ _ _ _ _ qq1692 qq1693 (@Cash.Proof.aj ℝ qq5 qq1694 qq1695)
                                                                            have qq1697 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1678 (Cash.Proof.heqMul _ _ _ qq1691 qq1696) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                                              (@Cash.Proof.right1 ℝ _ qq1694 qq1695 _ _ _ (@Cash.Proof.aj ℝ _ _ qq1695) (@Cash.Proof.aj ℝ _ qq1694 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1698 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq110
                                                                            have qq1699 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq108
                                                                            let qq1700 := Cash.Proof.pre (Cash.L.Lg qq110) 1 Cash.Proof.eps
                                                                            have qq1701 := @Cash.Proof.aLeaf ℝ qq5 qq1700 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1702 := @Cash.Proof.cLeaf ℝ qq5 qq1700 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1703 := Cash.Proof.pre (Cash.L.Lg qq108) 1 Cash.Proof.eps
                                                                            let qq1704 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1703
                                                                            have qq1705 := Cash.Proof.left1 _ _ _ _ _ qq1702 (@Cash.Proof.azr ℝ qq5 qq1704)
                                                                            have qq1706 := Cash.L.sqLinked _ _ _ _ _ _ qq1698 qq1699 qq302 qq1701 qq1705
                                                                            have qq1707 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3200000000, 0, 0⟩) (⟨3200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1703) (@Eq.refl Bool true)
                                                                            have qq1708 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3200000000, 0, 0⟩) (⟨0, 6400000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1700) (@Eq.refl Bool true)
                                                                            let qq1709 := Cash.Proof.leaf ⟨3200000000, 0, 0⟩ qq1703
                                                                            let qq1710 := Cash.Proof.leaf ⟨0, 6400000000, 0⟩ qq1700
                                                                            have qq1711 := Cash.Proof.mulL _ _ _ _ _ _ qq1707 qq1708 (@Cash.Proof.aj ℝ qq5 qq1709 qq1710)
                                                                            have qq1712 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1706)) qq1711
                                                                            have qq1713 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1697 qq1712 (@Cash.Proof.both ℝ _ _ _ qq1709 qq1710 _ _ _ (@Cash.Proof.left1 ℝ _ qq1694 _ qq1709 _ _
                                                                              (@Cash.Proof.aj ℝ _ _ qq1709) (@Cash.Proof.aj ℝ _ qq1694 _)) (@Cash.Proof.ajs ℝ _ _ qq1710) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1714 := @Cash.Proof.aLeaf ℝ qq5 qq595 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1715 := @Cash.Proof.cLeaf ℝ qq5 qq595 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1716 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq595) qq791 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq595) Cash.Proof.z qq791 qq1715
                                                                              (@Cash.Proof.azl ℝ qq5 qq791)
                                                                            have qq1717 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq79) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq77) qq396 qq1714 qq1716
                                                                            have qq1718 := @Cash.Proof.cLeaf ℝ qq5 qq789 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1719 := Cash.Proof.both _ _ _ _ _ _ _ qq1715 qq1718 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1720 := Cash.L.negD _ _ 4 qq1719 (Cash.L.packD _ _ qq1717)
                                                                            have qq1721 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq595) rfl
                                                                            have qq1722 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq789) rfl
                                                                            let qq1723 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq789
                                                                            have qq1724 := Cash.Proof.mulL _ _ _ _ _ _ qq1721 qq1722 (@Cash.Proof.aj ℝ qq5 qq596 qq1723)
                                                                            have qq1725 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1724 qq1720
                                                                            have qq1726 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq596 qq1723) Cash.Proof.Kind.eq qq1725
                                                                            have qq1727 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq595) rfl
                                                                            have qq1728 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5120000, 0⟩) (⟨2560000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq789) rfl
                                                                            let qq1729 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ qq595
                                                                            let qq1730 := Cash.Proof.leaf ⟨2560000, 0, 0⟩ qq789
                                                                            have qq1731 := Cash.Proof.mulL _ _ _ _ _ _ qq1727 qq1728 (@Cash.Proof.aj ℝ qq5 qq1729 qq1730)
                                                                            let qq1733 := Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps
                                                                            let qq1734 := Cash.Proof.pre (Cash.L.Lg qq67) 1 Cash.Proof.eps
                                                                            let qq1735 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1734
                                                                            let qq1736 := Cash.Proof.node qq334 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1733) qq1735)
                                                                            have qq1737 := @Cash.Proof.cLeaf ℝ qq5 qq1734 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq1738 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1733
                                                                            have qq1739 := Cash.Proof.left1 _ _ _ _ _ qq1737 (@Cash.Proof.azr ℝ qq5 qq1738)
                                                                            have qq1740 := Cash.Proof.both _ _ _ _ _ _ _ qq337 qq1739 (@Cash.Proof.azl ℝ qq5 qq1738)
                                                                            have qq1741 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq67) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq92)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq65) qq411 (@Cash.Proof.ajs ℝ qq5 qq1735 qq334) qq1740
                                                                            have qq1742 := @Cash.L.weaken ℝ _ qq65 1 3 rfl (Cash.L.refute _ _ qq370)
                                                                            have qq1743 := @Cash.Proof.cLeaf ℝ qq5 qq333 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1744 := @Cash.Proof.cLeaf ℝ qq5 qq1733 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1745 := @Cash.Proof.cLeaf ℝ qq5 qq1734 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1746 := Cash.Proof.both _ _ _ _ _ _ _ qq1744 qq1745 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1747 := Cash.Proof.both _ _ _ _ _ _ _ qq1743 qq1746 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1749 := fun (qq1732 : Cash.L.D qq1736 3) => Cash.L.orClash _ _ _ _ qq1741 qq1742 (Cash.L.negD _ _ _ qq1747 qq1732)
                                                                            have qq1750 := @Cash.L.unpackD ℝ qq5 qq1736 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1749)
                                                                            have qq1751 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq333) rfl
                                                                            have qq1752 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1733) rfl
                                                                            have qq1753 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1734) rfl
                                                                            have qq1754 := Cash.Proof.mulL _ _ _ _ _ _ qq1752 qq1753 (@Cash.Proof.aj ℝ _ _ _)
                                                                            let qq1755 := Cash.Proof.leaf ⟨0, 160000, 0⟩ qq333
                                                                            let qq1756 := Cash.Proof.leaf ⟨160000, 0, 0⟩ qq1733
                                                                            let qq1757 := Cash.Proof.leaf ⟨0, 160000, 0⟩ qq1734
                                                                            have qq1758 := @Cash.Proof.aj ℝ qq5 qq1755 (Cash.Proof.node qq1756 qq1757)
                                                                            have qq1759 := Cash.Proof.heqMul _ _ _ qq1750 (Cash.Proof.mulL _ _ _ _ _ _ qq1751 qq1754 qq1758)
                                                                            have qq1760 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1726 qq1731) qq1759 (@Cash.Proof.both ℝ _ qq1729 qq1730 qq1755 _ _ _ _
                                                                              (@Cash.Proof.aj ℝ _ qq1729 qq1755) (@Cash.Proof.right0 ℝ _ qq1756 qq1757 qq1730 _ _ (@Cash.Proof.aj ℝ _ qq1730 qq1756) (@Cash.Proof.aj ℝ _ _ qq1757))
                                                                              (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq1762 := Cash.Proof.pre (Cash.L.Lg qq116) 1 Cash.Proof.eps
                                                                            let qq1763 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1762
                                                                            let qq1764 := Cash.Proof.node qq230 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq627) qq1763)
                                                                            have qq1765 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq116
                                                                            have qq1766 := @Cash.Proof.cLeaf ℝ qq5 qq1762 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            let qq1767 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq627
                                                                            have qq1768 := Cash.Proof.left1 _ _ _ _ _ qq1766 (@Cash.Proof.azr ℝ qq5 qq1767)
                                                                            have qq1769 := Cash.Proof.both _ _ _ _ _ _ _ qq233 qq1768 (@Cash.Proof.azl ℝ qq5 qq1767)
                                                                            have qq1770 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1765 qq132 qq625 qq294 (@Cash.Proof.ajs ℝ qq5 qq1763 qq230) qq1769
                                                                            have qq1771 := @Cash.L.weaken ℝ _ qq114 1 3 rfl (Cash.L.refute _ _ qq256)
                                                                            have qq1772 := @Cash.Proof.cLeaf ℝ qq5 qq627 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1773 := @Cash.Proof.cLeaf ℝ qq5 qq1762 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1774 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq627) qq1763 qq1767 (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq1762) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1772 qq1773 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1775 := Cash.Proof.both _ _ _ _ _ _ _ qq1176 qq1774 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1777 := fun (qq1761 : Cash.L.D qq1764 3) => Cash.L.orClash _ _ _ _ qq1770 qq1771 (Cash.L.negD _ _ _ qq1775 qq1761)
                                                                            have qq1778 := @Cash.L.unpackD ℝ qq5 qq1764 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1777)
                                                                            have qq1779 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25600000000, 0⟩) (⟨0, 25600000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq229) rfl
                                                                            have qq1780 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 25600000000, 0⟩) (⟨25600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq627) rfl
                                                                            have qq1781 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25600000000, 0⟩) (⟨0, 25600000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1762) rfl
                                                                            let qq1782 := Cash.Proof.leaf ⟨25600000000, 0, 0⟩ qq627
                                                                            let qq1783 := Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq1762
                                                                            have qq1784 := Cash.Proof.mulL _ _ _ _ _ _ qq1780 qq1781 (@Cash.Proof.aj ℝ qq5 qq1782 qq1783)
                                                                            let qq1785 := Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq229
                                                                            have qq1786 := @Cash.Proof.aj ℝ qq5 qq1785 (Cash.Proof.node qq1782 qq1783)
                                                                            have qq1787 := Cash.Proof.heqMul _ _ _ qq1778 (Cash.Proof.mulL _ _ _ _ _ _ qq1779 qq1784 qq1786)
                                                                            have qq1788 := Cash.Proof.both _ _ _ _ _ _ _ qq667 qq548 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1789 := @Cash.Proof.cLeaf ℝ qq5 qq644 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1790 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq1789
                                                                            have qq1791 := @Cash.Proof.cLeaf ℝ qq5 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1792 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq1791
                                                                            have qq1793 := Cash.Proof.normSub _ _ _ _ _ qq1790 qq1792 (@Cash.Proof.aj ℝ qq5 qq645 qq14)
                                                                            have qq1794 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq1793 (And.right (And.right (Cash.L.Rules.inv qq3)))
                                                                            have qq1795 := Cash.L.negD _ _ 4 qq1788 (Cash.L.packD _ _ qq1794)
                                                                            have qq1796 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq980 qq551) Cash.Proof.Kind.eq qq1795
                                                                            have qq1797 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq644) rfl
                                                                            have qq1798 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq13) rfl
                                                                            have qq1799 := Cash.Proof.mulL _ _ _ _ _ _ qq1797 qq1798 (@Cash.Proof.aj ℝ qq5 qq645 qq14)
                                                                            have qq1800 := Cash.Proof.hadd _ _ _ _ _ qq1787 (Cash.Proof.heqMul _ _ _ qq1796 qq1799) (@Cash.Proof.both ℝ _ qq1785 _ qq645 qq14 _ _ _
                                                                              (@Cash.Proof.ajs ℝ _ qq1785 qq645) (@Cash.Proof.left0 ℝ _ qq1782 qq1783 qq14 _ _ (@Cash.Proof.aj ℝ _ qq1782 qq14) (@Cash.Proof.aj ℝ _ _ qq1783))
                                                                              (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1801 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1760 qq1800 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                              (@Cash.Proof.left1 ℝ _ qq1729 qq1755 _ _ _ (@Cash.Proof.ajs ℝ _ qq1755 _) (@Cash.Proof.aj ℝ _ qq1729 _)) (@Cash.Proof.both ℝ _ _ qq1757 _ qq1783 _ _ _
                                                                              (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ qq1757 qq1783) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            let qq1802 := Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq437) qq1695
                                                                            let qq1803 := Cash.Proof.node qq1802 qq1709
                                                                            let qq1804 := Cash.Proof.node qq1782 qq14
                                                                            let qq1805 := Cash.Proof.node (Cash.Proof.node qq1730 qq1756) qq1804
                                                                            let qq1806 := Cash.Proof.node qq1803 qq1805
                                                                            have qq1807 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1803 qq1805) (@Cash.Proof.aj ℝ qq5 qq1694 qq1806)
                                                                            let qq1808 := Cash.Proof.node qq1710 qq1783
                                                                            have qq1809 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1710 qq1783) (@Cash.Proof.aj ℝ qq5 qq1808 qq1757)
                                                                            let qq1810 := Cash.Proof.node qq1808 qq1757
                                                                            let qq1811 := Cash.Proof.leaf ⟨0, 10000, 0⟩ qq435
                                                                            have qq1812 := Cash.Proof.left0 _ _ _ _ _ qq1809 (@Cash.Proof.aj ℝ qq5 qq1810 qq1811)
                                                                            let qq1813 := Cash.Proof.node qq1694 qq1806
                                                                            let qq1814 := Cash.Proof.node qq1810 qq1811
                                                                            have qq1815 := Cash.Proof.both _ _ _ _ _ _ _ qq1807 qq1812 (@Cash.Proof.aj ℝ qq5 qq1813 qq1814)
                                                                            have qq1816 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1729 (Cash.Proof.node (Cash.Proof.node qq645 qq1785) qq1755)) (Cash.Proof.node qq1813 qq1814)
                                                                            have qq1817 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1713 qq1801 (Cash.Proof.right1 _ _ _ _ _ qq1815 qq1816)
                                                                            have qq1818 := @Cash.Proof.aLeaf ℝ qq5 qq229 (⟨0, 819200000000, 0⟩) (⟨0, 25600000000, 0⟩) (⟨0, 844800000000, 0⟩) rfl
                                                                            let qq1819 := Cash.Proof.node qq1635 qq645
                                                                            let qq1820 := Cash.Proof.leaf ⟨0, 844800000000, 0⟩ qq229
                                                                            have qq1821 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1635 qq645) qq1818 (@Cash.Proof.aj ℝ qq5 qq1819 qq1820)
                                                                            let qq1822 := Cash.Proof.node qq1819 qq1820
                                                                            have qq1823 := Cash.Proof.right0 _ _ _ _ _ qq1821 (@Cash.Proof.aj ℝ qq5 qq1822 qq1755)
                                                                            let qq1824 := Cash.Proof.node qq1822 qq1755
                                                                            have qq1825 := Cash.Proof.left0 _ _ _ _ _ qq1823 (@Cash.Proof.aj ℝ qq5 qq1824 qq1599)
                                                                            have qq1826 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) qq1729
                                                                            let qq1827 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) qq1729
                                                                            have qq1828 := Cash.Proof.left0 _ _ _ _ _ qq1826 (@Cash.Proof.aj ℝ qq5 qq1827 qq1617)
                                                                            have qq1829 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1827 qq1617) (Cash.Proof.node qq1824 qq1599)
                                                                            have qq1830 := Cash.Proof.both _ _ _ _ _ _ _ qq1828 qq1825 qq1829
                                                                            have qq1831 := @Cash.Proof.cLeaf ℝ qq5 qq1557 (⟨409600000000, 0, 0⟩) (⟨0, 409600000000, 0⟩) rfl
                                                                            have qq1832 := @Cash.Proof.left1 ℝ _ qq1550 (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ qq1557) qq1694 Cash.Proof.z qq1550 qq1831 (@Cash.Proof.azr ℝ qq5 qq1550)
                                                                            have qq1833 := Cash.Proof.left1 _ _ _ _ _ qq1832 (@Cash.Proof.aj ℝ qq5 qq1575 qq1550)
                                                                            let qq1834 := Cash.Proof.node qq1575 qq1550
                                                                            have qq1835 := Cash.Proof.left0 _ _ _ _ _ qq1833 (@Cash.Proof.aj ℝ qq5 qq1834 qq1657)
                                                                            let qq1836 := Cash.Proof.node qq1834 qq1657
                                                                            have qq1837 := Cash.Proof.right0 _ _ _ _ _ qq1835 (@Cash.Proof.aj ℝ qq5 qq1836 qq1806)
                                                                            let qq1838 := Cash.Proof.node qq1551 qq1757
                                                                            have qq1839 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1551 qq1757) (@Cash.Proof.aj ℝ qq5 qq1808 qq1838)
                                                                            let qq1840 := Cash.Proof.node qq1808 qq1838
                                                                            let qq1841 := Cash.Proof.node qq1648 qq1811
                                                                            have qq1842 := Cash.Proof.both _ _ _ _ _ _ _ qq1839 (@Cash.Proof.aj ℝ qq5 qq1648 qq1811) (@Cash.Proof.aj ℝ qq5 qq1840 qq1841)
                                                                            have qq1843 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1836 qq1806) (Cash.Proof.node qq1840 qq1841)
                                                                            have qq1844 := Cash.Proof.both _ _ _ _ _ _ _ qq1837 qq1842 qq1843
                                                                            have qq1845 := Cash.Proof.both _ _ _ _ _ _ _ qq1830 qq1844 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1846 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1670 qq1817 qq1845
                                                                            have qq1847 := @Cash.Proof.aLeaf ℝ qq5 qq630 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1848 := @Cash.Proof.cLeaf ℝ qq5 qq630 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1849 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1700)
                                                                            have qq1850 := Cash.L.sqLinked _ _ _ _ _ _ qq626 qq1698 qq299 qq1847 (Cash.Proof.left0 _ _ _ _ _ qq1848 qq1849)
                                                                            have qq1851 := @Cash.Proof.cLeaf ℝ qq5 qq1700 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1852 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq630) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1700) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq630) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq1700) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1848 qq1851 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1853 := Cash.L.negD _ _ 4 qq1852 (Cash.L.packD _ _ qq1850)
                                                                            have qq1854 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq630) rfl
                                                                            have qq1855 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1700) rfl
                                                                            let qq1856 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1700
                                                                            have qq1857 := Cash.Proof.mulL _ _ _ _ _ _ qq1854 qq1855 (@Cash.Proof.aj ℝ qq5 qq631 qq1856)
                                                                            have qq1858 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1857 qq1853
                                                                            have qq1859 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq631 qq1856) Cash.Proof.Kind.eq qq1858
                                                                            have qq1860 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12800000000, 0⟩) (⟨0, 12800000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq630) rfl
                                                                            have qq1861 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 12800000000, 0⟩) (⟨6400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1700) rfl
                                                                            let qq1862 := Cash.Proof.leaf ⟨0, 12800000000, 0⟩ qq630
                                                                            let qq1863 := Cash.Proof.leaf ⟨6400000000, 0, 0⟩ qq1700
                                                                            have qq1864 := Cash.Proof.mulL _ _ _ _ _ _ qq1860 qq1861 (@Cash.Proof.aj ℝ qq5 qq1862 qq1863)
                                                                            have qq1865 := @Cash.Proof.aLeaf ℝ qq5 qq1641 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1866 := @Cash.Proof.cLeaf ℝ qq5 qq1641 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1867 := Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps
                                                                            let qq1868 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1867
                                                                            have qq1869 := Cash.Proof.left0 _ _ _ _ _ qq1866 (@Cash.Proof.azl ℝ qq5 qq1868)
                                                                            have qq1870 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq45) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq43) qq498 qq1865 qq1869
                                                                            have qq1871 := @Cash.Proof.cLeaf ℝ qq5 qq1867 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1872 := Cash.Proof.both _ _ _ _ _ _ _ qq1866 qq1871 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1873 := Cash.L.negD _ _ 4 qq1872 (Cash.L.packD _ _ qq1870)
                                                                            have qq1874 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1641) rfl
                                                                            have qq1875 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1867) rfl
                                                                            let qq1876 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1867
                                                                            have qq1877 := Cash.Proof.mulL _ _ _ _ _ _ qq1874 qq1875 (@Cash.Proof.aj ℝ qq5 qq1642 qq1876)
                                                                            have qq1878 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1877 qq1873
                                                                            have qq1879 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq1642 qq1876) Cash.Proof.Kind.eq qq1878
                                                                            have qq1880 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1641) rfl
                                                                            have qq1881 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1867) rfl
                                                                            let qq1882 := Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1641
                                                                            have qq1883 := @Cash.Proof.aj ℝ qq5 qq1882 (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1867)
                                                                            have qq1884 := Cash.Proof.heqMul _ _ _ qq1879 (Cash.Proof.mulL _ _ _ _ _ _ qq1880 qq1881 qq1883)
                                                                            have qq1885 := @Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq144
                                                                            have qq1886 := @Cash.Proof.aLeaf ℝ qq5 qq185 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1887 := @Cash.Proof.cLeaf ℝ qq5 qq185 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1888 := Cash.Proof.pre (Cash.L.Lg qq144) 1 Cash.Proof.eps
                                                                            let qq1889 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1888
                                                                            have qq1890 := Cash.Proof.left0 _ _ _ _ _ qq1887 (@Cash.Proof.azl ℝ qq5 qq1889)
                                                                            have qq1891 := Cash.L.sqLinked _ _ _ _ _ _ qq148 qq1885 qq204 qq1886 qq1890
                                                                            have qq1892 := @Cash.Proof.cLeaf ℝ qq5 qq1888 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1893 := Cash.Proof.both _ _ _ _ _ _ _ qq1887 qq1892 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1894 := Cash.L.negD _ _ 4 qq1893 (Cash.L.packD _ _ qq1891)
                                                                            have qq1895 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq185) rfl
                                                                            have qq1896 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1888) rfl
                                                                            let qq1897 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1888
                                                                            have qq1898 := Cash.Proof.mulL _ _ _ _ _ _ qq1895 qq1896 (@Cash.Proof.aj ℝ qq5 qq186 qq1897)
                                                                            have qq1899 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1898 qq1894
                                                                            have qq1900 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq186 qq1897) Cash.Proof.Kind.eq qq1899
                                                                            have qq1901 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32000000000000, 0⟩) (⟨0, 32000000000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq185) rfl
                                                                            have qq1902 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32000000000000, 0⟩) (⟨16000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1888) rfl
                                                                            let qq1903 := Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ qq185
                                                                            have qq1904 := @Cash.Proof.aj ℝ qq5 qq1903 (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ qq1888)
                                                                            have qq1905 := Cash.Proof.heqMul _ _ _ qq1900 (Cash.Proof.mulL _ _ _ _ _ _ qq1901 qq1902 qq1904)
                                                                            have qq1906 := @Cash.Proof.aLeaf ℝ qq5 qq1163 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1907 := @Cash.Proof.cLeaf ℝ qq5 qq1163 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1908 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1163) qq1763 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1163) Cash.Proof.z qq1763 qq1907
                                                                              (@Cash.Proof.azl ℝ qq5 qq1763)
                                                                            have qq1909 := Cash.L.sqLinked _ _ _ _ _ _ qq1168 qq1765 qq292 qq1906 qq1908
                                                                            have qq1910 := Cash.Proof.both _ _ _ _ _ _ _ qq1907 qq1773 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1911 := Cash.L.negD _ _ 4 qq1910 (Cash.L.packD _ _ qq1909)
                                                                            have qq1912 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1163) rfl
                                                                            have qq1913 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1762) rfl
                                                                            have qq1914 := Cash.Proof.mulL _ _ _ _ _ _ qq1912 qq1913 (@Cash.Proof.aj ℝ _ qq1170 _)
                                                                            have qq1915 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1914 qq1911
                                                                            have qq1916 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq1170 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1762)) Cash.Proof.Kind.eq qq1915
                                                                            have qq1917 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨0, 51200000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1163) rfl
                                                                            have qq1918 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 51200000000, 0⟩) (⟨25600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1762) rfl
                                                                            have qq1919 := Cash.Proof.mulL _ _ _ _ _ _ qq1917 qq1918 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq1920 := @Cash.Proof.aLeaf ℝ qq5 qq1888 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1921 := @Cash.Proof.cLeaf ℝ qq5 qq1888 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1922 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1298)
                                                                            have qq1923 := Cash.L.sqLinked _ _ _ _ _ _ qq1885 qq1297 qq206 qq1920 (Cash.Proof.left0 _ _ _ _ _ qq1921 qq1922)
                                                                            have qq1924 := @Cash.Proof.cLeaf ℝ qq5 qq1298 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1925 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1888) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1298) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1888) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq1298) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1921 qq1924 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1926 := Cash.L.negD _ _ 4 qq1925 (Cash.L.packD _ _ qq1923)
                                                                            have qq1927 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1888) rfl
                                                                            have qq1928 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1298) rfl
                                                                            let qq1929 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1298
                                                                            have qq1930 := Cash.Proof.mulL _ _ _ _ _ _ qq1927 qq1928 (@Cash.Proof.aj ℝ qq5 qq1889 qq1929)
                                                                            have qq1931 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1930 qq1926
                                                                            have qq1932 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq1889 qq1929) Cash.Proof.Kind.eq qq1931
                                                                            have qq1933 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16000000000000, 0⟩) (⟨0, 16000000000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1888) rfl
                                                                            have qq1934 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16000000000000, 0⟩) (⟨8000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1298) rfl
                                                                            let qq1935 := Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ qq1298
                                                                            have qq1936 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ qq1888) qq1935
                                                                            have qq1937 := Cash.Proof.heqMul _ _ _ qq1932 (Cash.Proof.mulL _ _ _ _ _ _ qq1933 qq1934 qq1936)
                                                                            have qq1938 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1916 qq1919) qq1937 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ qq1935 _ _ _
                                                                              (@Cash.Proof.aj ℝ _ _ qq1935) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1939 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1905 qq1938 (@Cash.Proof.both ℝ _ qq1903 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ qq1903 _)
                                                                              (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq1888 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1940 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1884 qq1939 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ qq1882 _ _ _ _
                                                                              (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ qq1882 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1941 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1859 qq1864) qq1940 (@Cash.Proof.both ℝ _ qq1862 qq1863 _ _ _ _ _
                                                                              (@Cash.Proof.aj ℝ _ qq1862 _) (@Cash.Proof.right1 ℝ _ qq1882 _ qq1863 _ _ (@Cash.Proof.aj ℝ _ qq1863 _) (@Cash.Proof.aj ℝ _ qq1882 _)) (@Cash.Proof.aj ℝ _ _ _))
                                                                            have qq1942 := @Cash.Proof.aLeaf ℝ qq5 qq934 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1943 := @Cash.Proof.cLeaf ℝ qq5 qq934 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            let qq1944 := Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps
                                                                            let qq1945 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1944
                                                                            have qq1946 := Cash.Proof.left0 _ _ _ _ _ qq1943 (@Cash.Proof.azl ℝ qq5 qq1945)
                                                                            have qq1947 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq21) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq19) qq528 qq1942 qq1946
                                                                            have qq1948 := @Cash.Proof.cLeaf ℝ qq5 qq1944 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1949 := Cash.Proof.both _ _ _ _ _ _ _ qq1943 qq1948 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1950 := Cash.L.negD _ _ 4 qq1949 (Cash.L.packD _ _ qq1947)
                                                                            have qq1951 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq934) rfl
                                                                            have qq1952 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1944) rfl
                                                                            let qq1953 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1944
                                                                            have qq1954 := Cash.Proof.mulL _ _ _ _ _ _ qq1951 qq1952 (@Cash.Proof.aj ℝ qq5 qq935 qq1953)
                                                                            have qq1955 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1954 qq1950
                                                                            have qq1956 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq935 qq1953) Cash.Proof.Kind.eq qq1955
                                                                            have qq1957 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq934) rfl
                                                                            have qq1958 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1944) rfl
                                                                            let qq1959 := Cash.Proof.leaf ⟨0, 8, 0⟩ qq934
                                                                            let qq1960 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq1944
                                                                            have qq1961 := Cash.Proof.mulL _ _ _ _ _ _ qq1957 qq1958 (@Cash.Proof.aj ℝ qq5 qq1959 qq1960)
                                                                            have qq1962 := @Cash.Proof.aLeaf ℝ qq5 qq1530 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1963 := @Cash.Proof.cLeaf ℝ qq5 qq1530 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1964 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq679)
                                                                            have qq1965 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq29) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq27) qq518 qq1962
                                                                              (Cash.Proof.left0 _ _ _ _ _ qq1963 qq1964)
                                                                            have qq1966 := @Cash.Proof.cLeaf ℝ qq5 qq679 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq1967 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1530) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq679) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1530) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq679) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1963 qq1966 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq1968 := Cash.L.negD _ _ 4 qq1967 (Cash.L.packD _ _ qq1965)
                                                                            have qq1969 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1530) rfl
                                                                            have qq1970 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq679) rfl
                                                                            let qq1971 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq679
                                                                            have qq1972 := Cash.Proof.mulL _ _ _ _ _ _ qq1969 qq1970 (@Cash.Proof.aj ℝ qq5 qq1531 qq1971)
                                                                            have qq1973 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq1972 qq1968
                                                                            have qq1974 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq1531 qq1971) Cash.Proof.Kind.eq qq1973
                                                                            have qq1975 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1530) rfl
                                                                            have qq1976 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq679) rfl
                                                                            let qq1977 := Cash.Proof.leaf ⟨0, 64, 0⟩ qq1530
                                                                            let qq1978 := Cash.Proof.leaf ⟨32, 0, 0⟩ qq679
                                                                            have qq1979 := Cash.Proof.mulL _ _ _ _ _ _ qq1975 qq1976 (@Cash.Proof.aj ℝ qq5 qq1977 qq1978)
                                                                            have qq1980 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1956 qq1961) (Cash.Proof.heqMul _ _ _ qq1974 qq1979) (@Cash.Proof.left1 ℝ _ qq1959 qq1960 _ _ _
                                                                              (@Cash.Proof.right1 ℝ _ qq1977 qq1978 qq1960 _ _ (@Cash.Proof.aj ℝ _ qq1960 qq1978) (@Cash.Proof.aj ℝ _ qq1977 _)) (@Cash.Proof.aj ℝ _ qq1959 _))
                                                                            let qq1981 := Cash.Proof.pre (Cash.L.Lg qq63) 1 Cash.Proof.eps
                                                                            have qq1982 := @Cash.Proof.aLeaf ℝ qq5 qq1981 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1983 := @Cash.Proof.cLeaf ℝ qq5 qq1981 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq1984 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1541)
                                                                            have qq1985 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq63) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq61) qq416 qq1982
                                                                              (Cash.Proof.left1 _ _ _ _ _ qq1983 qq1984)
                                                                            have qq1986 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000, 0, 0⟩) (⟨40000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1541) rfl
                                                                            have qq1987 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40000, 0, 0⟩) (⟨0, 80000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1981) (@Eq.refl Bool true)
                                                                            let qq1988 := Cash.Proof.leaf ⟨40000, 0, 0⟩ qq1541
                                                                            let qq1989 := Cash.Proof.leaf ⟨0, 80000, 0⟩ qq1981
                                                                            have qq1990 := Cash.Proof.mulL _ _ _ _ _ _ qq1986 qq1987 (@Cash.Proof.aj ℝ qq5 qq1988 qq1989)
                                                                            have qq1991 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1985)) qq1990
                                                                            let qq1993 := Cash.Proof.node qq452 (Cash.Proof.node qq1868 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq854))
                                                                            have qq1994 := @Cash.Proof.cLeaf ℝ qq5 qq1867 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq1995 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq854)
                                                                            have qq1996 := Cash.Proof.both _ _ _ _ _ _ _ qq1093 (Cash.Proof.left0 _ _ _ _ _ qq1994 qq1995) qq1995
                                                                            have qq1997 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq43) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq50)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq41) qq500 (@Cash.Proof.ajs ℝ qq5 qq1868 qq452) qq1996
                                                                            have qq1998 := @Cash.L.weaken ℝ _ qq41 1 3 rfl (Cash.L.refute _ _ qq464)
                                                                            have qq1999 := @Cash.Proof.cLeaf ℝ qq5 qq854 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq2000 := @Cash.Proof.both ℝ _ qq1868 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq854) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1867) (Cash.Proof.leaf
                                                                              ⟨1, 0, 0⟩ qq854) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1871 qq1999 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2001 := Cash.Proof.both _ _ _ _ _ _ _ qq1100 qq2000 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2003 := fun (qq1992 : Cash.L.D qq1993 3) => Cash.L.orClash _ _ _ _ qq1997 qq1998 (Cash.L.negD _ _ _ qq2001 qq1992)
                                                                            have qq2004 := @Cash.L.unpackD ℝ qq5 qq1993 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2003)
                                                                            have qq2005 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq451) rfl
                                                                            have qq2006 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1867) rfl
                                                                            have qq2007 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq854) rfl
                                                                            let qq2008 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1867
                                                                            let qq2009 := Cash.Proof.leaf ⟨1024, 0, 0⟩ qq854
                                                                            have qq2010 := Cash.Proof.mulL _ _ _ _ _ _ qq2006 qq2007 (@Cash.Proof.aj ℝ qq5 qq2008 qq2009)
                                                                            let qq2011 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq451
                                                                            have qq2012 := @Cash.Proof.aj ℝ qq5 qq2011 (Cash.Proof.node qq2008 qq2009)
                                                                            have qq2013 := Cash.Proof.heqMul _ _ _ qq2004 (Cash.Proof.mulL _ _ _ _ _ _ qq2005 qq2010 qq2012)
                                                                            let qq2014 := Cash.Proof.node qq1988 qq2009
                                                                            have qq2015 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1988 qq2009) (@Cash.Proof.aj ℝ qq5 qq2008 qq2014)
                                                                            let qq2016 := Cash.Proof.node qq2008 qq2014
                                                                            have qq2017 := Cash.Proof.left0 _ _ _ _ _ qq2015 (@Cash.Proof.aj ℝ qq5 qq2016 qq1989)
                                                                            have qq2018 := @Cash.Proof.aj ℝ qq5 qq2011 (Cash.Proof.node qq2016 qq1989)
                                                                            have qq2019 := Cash.Proof.hadd _ _ _ _ _ qq1991 qq2013 (Cash.Proof.right1 _ _ _ _ _ qq2017 qq2018)
                                                                            have qq2020 := @Cash.Proof.aLeaf ℝ qq5 qq1368 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2021 := @Cash.Proof.cLeaf ℝ qq5 qq1368 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2022 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1368) qq1735 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1368) Cash.Proof.z qq1735 qq2021
                                                                              (@Cash.Proof.azl ℝ qq5 qq1735)
                                                                            have qq2023 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq69) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq67) qq408 qq2020 qq2022
                                                                            have qq2024 := Cash.Proof.both _ _ _ _ _ _ _ qq2021 qq1745 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2025 := Cash.L.negD _ _ 4 qq2024 (Cash.L.packD _ _ qq2023)
                                                                            have qq2026 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1368) rfl
                                                                            have qq2027 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1734) rfl
                                                                            let qq2028 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1734
                                                                            have qq2029 := Cash.Proof.mulL _ _ _ _ _ _ qq2026 qq2027 (@Cash.Proof.aj ℝ qq5 qq1369 qq2028)
                                                                            have qq2030 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq2029 qq2025
                                                                            have qq2031 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq1369 qq2028) Cash.Proof.Kind.eq qq2030
                                                                            have qq2032 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 320000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1368) rfl
                                                                            have qq2033 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320000, 0⟩) (⟨160000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1734) rfl
                                                                            let qq2034 := Cash.Proof.leaf ⟨0, 320000, 0⟩ qq1368
                                                                            let qq2035 := Cash.Proof.leaf ⟨160000, 0, 0⟩ qq1734
                                                                            have qq2036 := Cash.Proof.mulL _ _ _ _ _ _ qq2032 qq2033 (@Cash.Proof.aj ℝ qq5 qq2034 qq2035)
                                                                            let qq2037 := Cash.Proof.node qq2014 qq2035
                                                                            have qq2038 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq2014 qq2035) (@Cash.Proof.aj ℝ qq5 qq2008 qq2037)
                                                                            let qq2039 := Cash.Proof.node qq2008 qq2037
                                                                            have qq2040 := Cash.Proof.left0 _ _ _ _ _ qq2038 (@Cash.Proof.aj ℝ qq5 qq2039 qq1989)
                                                                            have qq2041 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq2011 qq2034) (Cash.Proof.node qq2039 qq1989)
                                                                            have qq2042 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq2011 qq2034) qq2040 qq2041
                                                                            have qq2043 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq2019 (Cash.Proof.heqMul _ _ _ qq2031 qq2036) qq2042
                                                                            let qq2044 := Cash.Proof.node qq1960 qq1978
                                                                            let qq2045 := Cash.Proof.node qq2044 qq2037
                                                                            have qq2046 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq2044 qq2037) (@Cash.Proof.aj ℝ qq5 qq2008 qq2045)
                                                                            let qq2047 := Cash.Proof.node qq2008 qq2045
                                                                            have qq2048 := Cash.Proof.right0 _ _ _ _ _ qq2046 (@Cash.Proof.aj ℝ qq5 qq2047 qq1989)
                                                                            let qq2049 := Cash.Proof.node qq2047 qq1989
                                                                            have qq2050 := Cash.Proof.left1 _ _ _ _ _ qq2048 (@Cash.Proof.aj ℝ qq5 qq1977 qq2049)
                                                                            let qq2051 := Cash.Proof.node qq1959 qq2034
                                                                            have qq2052 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1959 qq2034) (@Cash.Proof.aj ℝ qq5 qq2011 qq2051)
                                                                            have qq2053 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq2011 qq2051) (Cash.Proof.node qq1977 qq2049)
                                                                            have qq2054 := Cash.Proof.both _ _ _ _ _ _ _ qq2052 qq2050 qq2053
                                                                            have qq2055 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1980 qq2043 qq2054
                                                                            let qq2057 := Cash.Proof.node (Cash.Proof.node qq452 qq858) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1116)
                                                                            have qq2058 := @Cash.Proof.cLeaf ℝ qq5 qq857 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq2059 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq451) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq857) qq452 qq858 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1093 qq2058 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2060 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1116)
                                                                            have qq2061 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq39) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq50)
                                                                              (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq37) qq505 (@Cash.Proof.ajs ℝ qq5 qq858 qq452) (Cash.Proof.left0 _ _ _ _ _ qq2059 qq2060)
                                                                            have qq2062 := @Cash.L.weaken ℝ _ qq37 1 3 rfl (Cash.L.refute _ _ qq468)
                                                                            have qq2063 := @Cash.Proof.cLeaf ℝ qq5 qq1116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                            have qq2064 := @Cash.Proof.cLeaf ℝ qq5 qq857 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq2065 := @Cash.Proof.both ℝ _ qq452 qq858 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq451) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq857) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1100 qq2064 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2066 := Cash.Proof.both _ _ _ _ _ _ _ qq2065 qq2063 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2068 := fun (qq2056 : Cash.L.D qq2057 3) => Cash.L.orClash _ _ _ _ qq2061 qq2062 (Cash.L.negD _ _ _ qq2066 qq2056)
                                                                            have qq2069 := @Cash.L.unpackD ℝ qq5 qq2057 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2068)
                                                                            have qq2070 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1116) rfl
                                                                            have qq2071 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq451) rfl
                                                                            have qq2072 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq857) rfl
                                                                            let qq2073 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq451
                                                                            let qq2074 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq857
                                                                            have qq2075 := Cash.Proof.mulL _ _ _ _ _ _ qq2071 qq2072 (@Cash.Proof.aj ℝ qq5 qq2073 qq2074)
                                                                            let qq2076 := Cash.Proof.leaf ⟨512, 0, 0⟩ qq1116
                                                                            have qq2077 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq2073 qq2074) qq2076
                                                                            have qq2078 := Cash.Proof.heqMul _ _ _ qq2069 (Cash.Proof.mulL _ _ _ _ _ _ qq2075 qq2070 qq2077)
                                                                            let qq2079 := Cash.Proof.node qq2045 qq2076
                                                                            have qq2080 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq2045 qq2076) (@Cash.Proof.aj ℝ qq5 qq2008 qq2079)
                                                                            let qq2081 := Cash.Proof.node qq2008 qq2079
                                                                            have qq2082 := Cash.Proof.left0 _ _ _ _ _ qq2080 (@Cash.Proof.aj ℝ qq5 qq2081 qq1989)
                                                                            let qq2083 := Cash.Proof.node qq2081 qq1989
                                                                            have qq2084 := Cash.Proof.left1 _ _ _ _ _ qq2082 (@Cash.Proof.aj ℝ qq5 qq1977 qq2083)
                                                                            have qq2085 := @Cash.Proof.aLeaf ℝ qq5 qq451 (⟨0, 1024, 0⟩) (⟨0, 512, 0⟩) (⟨0, 1536, 0⟩) rfl
                                                                            let qq2086 := Cash.Proof.leaf ⟨0, 1536, 0⟩ qq451
                                                                            have qq2087 := Cash.Proof.right0 _ _ _ _ _ qq2085 (@Cash.Proof.aj ℝ qq5 qq2086 qq2074)
                                                                            let qq2088 := Cash.Proof.node qq2086 qq2074
                                                                            have qq2089 := Cash.Proof.left0 _ _ _ _ _ qq2087 (@Cash.Proof.aj ℝ qq5 qq2088 qq2051)
                                                                            have qq2090 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq2088 qq2051) (Cash.Proof.node qq1977 qq2083)
                                                                            have qq2091 := Cash.Proof.both _ _ _ _ _ _ _ qq2089 qq2084 qq2090
                                                                            have qq2092 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq2055 qq2078 qq2091
                                                                            have qq2093 := @Cash.Proof.cLeaf ℝ qq5 qq1867 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                                                            let qq2094 := Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ qq1762) qq1935
                                                                            have qq2095 := Cash.Proof.left0 _ _ _ _ _ qq2093 (@Cash.Proof.azl ℝ qq5 qq2094)
                                                                            have qq2096 := Cash.Proof.left1 _ _ _ _ _ qq2095 (@Cash.Proof.aj ℝ qq5 qq1863 qq2094)
                                                                            let qq2097 := Cash.Proof.node qq1863 qq2094
                                                                            have qq2098 := Cash.Proof.right0 _ _ _ _ _ qq2096 (@Cash.Proof.aj ℝ qq5 qq2097 qq2079)
                                                                            let qq2099 := Cash.Proof.node qq2097 qq2079
                                                                            have qq2100 := Cash.Proof.right0 _ _ _ _ _ qq2098 (@Cash.Proof.aj ℝ qq5 qq2099 qq1989)
                                                                            let qq2101 := Cash.Proof.node qq1977 qq1882
                                                                            let qq2102 := Cash.Proof.node qq2099 qq1989
                                                                            have qq2103 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1882 qq1977) qq2100 (@Cash.Proof.aj ℝ qq5 qq2101 qq2102)
                                                                            let qq2104 := Cash.Proof.node qq1862 qq2074
                                                                            have qq2105 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1862 qq2074) (@Cash.Proof.aj ℝ qq5 qq2086 qq2104)
                                                                            let qq2106 := Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq1163
                                                                            let qq2107 := Cash.Proof.node qq2106 qq1903
                                                                            let qq2108 := Cash.Proof.node qq2107 qq2034
                                                                            have qq2109 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq2107 qq2034) (@Cash.Proof.aj ℝ qq5 qq1959 qq2108)
                                                                            let qq2110 := Cash.Proof.node qq2086 qq2104
                                                                            let qq2111 := Cash.Proof.node qq1959 qq2108
                                                                            have qq2112 := Cash.Proof.both _ _ _ _ _ _ _ qq2105 qq2109 (@Cash.Proof.aj ℝ qq5 qq2110 qq2111)
                                                                            have qq2113 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq2110 qq2111) (Cash.Proof.node qq2101 qq2102)
                                                                            have qq2114 := Cash.Proof.both _ _ _ _ _ _ _ qq2112 qq2103 qq2113
                                                                            have qq2115 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1941 qq2092 qq2114
                                                                            have qq2116 := @Cash.Proof.aLeaf ℝ qq5 qq1944 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2117 := @Cash.Proof.cLeaf ℝ qq5 qq1944 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2118 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1074)
                                                                            have qq2119 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq19) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq17) qq531 qq2116
                                                                              (Cash.Proof.left0 _ _ _ _ _ qq2117 qq2118)
                                                                            have qq2120 := @Cash.Proof.cLeaf ℝ qq5 qq1074 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq2121 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1944) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1074) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1944) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq1074) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2117 qq2120 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2122 := Cash.L.negD _ _ 4 qq2121 (Cash.L.packD _ _ qq2119)
                                                                            have qq2123 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1944) rfl
                                                                            have qq2124 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1074) (@Eq.refl Bool true)
                                                                            let qq2125 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1074
                                                                            have qq2126 := Cash.Proof.mulL _ _ _ _ _ _ qq2123 qq2124 (@Cash.Proof.aj ℝ qq5 qq1945 qq2125)
                                                                            have qq2127 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq2126 qq2122
                                                                            have qq2128 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq1945 qq2125) Cash.Proof.Kind.eq qq2127
                                                                            have qq2129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1944) rfl
                                                                            have qq2130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1074) rfl
                                                                            let qq2131 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq1944
                                                                            have qq2132 := Cash.Proof.mulL _ _ _ _ _ _ qq2129 qq2130 (@Cash.Proof.aj ℝ qq5 qq2131 qq1078)
                                                                            have qq2133 := @Cash.Proof.aLeaf ℝ qq5 qq451 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2134 := @Cash.Proof.cLeaf ℝ qq5 qq451 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2135 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1638)
                                                                            have qq2136 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq50) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq47) qq493 qq2133
                                                                              (Cash.Proof.left0 _ _ _ _ _ qq2134 qq2135)
                                                                            have qq2137 := @Cash.Proof.cLeaf ℝ qq5 qq1638 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq2138 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq451) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1638) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq451) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq1638) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2134 qq2137 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2139 := Cash.L.negD _ _ 4 qq2138 (Cash.L.packD _ _ qq2136)
                                                                            have qq2140 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq451) rfl
                                                                            have qq2141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1638) rfl
                                                                            let qq2142 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1638
                                                                            have qq2143 := Cash.Proof.mulL _ _ _ _ _ _ qq2140 qq2141 (@Cash.Proof.aj ℝ qq5 qq452 qq2142)
                                                                            have qq2144 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq2143 qq2139
                                                                            have qq2145 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq452 qq2142) Cash.Proof.Kind.eq qq2144
                                                                            have qq2146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq451) rfl
                                                                            have qq2147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1638) rfl
                                                                            let qq2148 := Cash.Proof.leaf ⟨0, 8192, 0⟩ qq451
                                                                            let qq2149 := Cash.Proof.leaf ⟨4096, 0, 0⟩ qq1638
                                                                            have qq2150 := Cash.Proof.mulL _ _ _ _ _ _ qq2146 qq2147 (@Cash.Proof.aj ℝ qq5 qq2148 qq2149)
                                                                            have qq2151 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq2128 qq2132) (Cash.Proof.heqMul _ _ _ qq2145 qq2150) (@Cash.Proof.right1 ℝ _ qq2148 qq2149 _ _ _
                                                                              (@Cash.Proof.left1 ℝ _ qq2131 qq1078 qq2149 _ _ (@Cash.Proof.aj ℝ _ qq1078 qq2149) (@Cash.Proof.aj ℝ _ qq2131 _)) (@Cash.Proof.aj ℝ _ qq2148 _))
                                                                            have qq2152 := @Cash.Proof.aLeaf ℝ qq5 qq1544 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2153 := @Cash.Proof.cLeaf ℝ qq5 qq1544 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2154 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq435)
                                                                            have qq2155 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq59) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq57) qq421 qq2152
                                                                              (Cash.Proof.left0 _ _ _ _ _ qq2153 qq2154)
                                                                            have qq2156 := @Cash.Proof.cLeaf ℝ qq5 qq435 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq2157 := Cash.Proof.both _ _ _ _ _ _ _ qq2153 qq2156 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2158 := Cash.L.negD _ _ 4 qq2157 (Cash.L.packD _ _ qq2155)
                                                                            have qq2159 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1544) rfl
                                                                            have qq2160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq435) rfl
                                                                            let qq2161 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq435
                                                                            have qq2162 := Cash.Proof.mulL _ _ _ _ _ _ qq2159 qq2160 (@Cash.Proof.aj ℝ qq5 qq1545 qq2161)
                                                                            have qq2163 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq2162 qq2158
                                                                            have qq2164 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq1545 qq2161) Cash.Proof.Kind.eq qq2163
                                                                            have qq2165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20000, 0⟩) (⟨0, 20000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1544) rfl
                                                                            have qq2166 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20000, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq435) rfl
                                                                            let qq2167 := Cash.Proof.leaf ⟨0, 20000, 0⟩ qq1544
                                                                            let qq2168 := Cash.Proof.leaf ⟨10000, 0, 0⟩ qq435
                                                                            have qq2169 := Cash.Proof.mulL _ _ _ _ _ _ qq2165 qq2166 (@Cash.Proof.aj ℝ qq5 qq2167 qq2168)
                                                                            have qq2170 := @Cash.Proof.aLeaf ℝ qq5 qq973 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2171 := @Cash.Proof.cLeaf ℝ qq5 qq973 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2172 := @Cash.Proof.left1 ℝ _ qq1315 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq973) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq973) Cash.Proof.z qq1315 qq2171
                                                                              (@Cash.Proof.azr ℝ qq5 qq1315)
                                                                            have qq2173 := Cash.L.sqLinked _ _ _ _ _ _ qq971 qq1314 qq654 qq2170 qq2172
                                                                            have qq2174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ qq5 qq1312) rfl
                                                                            have qq2175 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq973) rfl
                                                                            let qq2176 := Cash.Proof.leaf ⟨0, 1, 3⟩ qq1312
                                                                            let qq2177 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq973
                                                                            have qq2178 := Cash.Proof.mulL _ _ _ _ _ _ qq2174 qq2175 (@Cash.Proof.aj ℝ qq5 qq2176 qq2177)
                                                                            have qq2179 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq2173)) qq2178
                                                                            have qq2180 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq2164 qq2169) qq2179 (@Cash.Proof.right1 ℝ _ qq2176 qq2177 _ _ _
                                                                              (@Cash.Proof.left1 ℝ _ qq2167 qq2168 qq2177 _ _ (@Cash.Proof.aj ℝ _ qq2168 qq2177) (@Cash.Proof.aj ℝ _ qq2167 _)) (@Cash.Proof.aj ℝ _ qq2176 _))
                                                                            let qq2181 := Cash.Proof.node qq1078 qq2149
                                                                            let qq2182 := Cash.Proof.node qq2168 qq2177
                                                                            let qq2183 := Cash.Proof.node qq2181 qq2182
                                                                            have qq2184 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq2181 qq2182) (@Cash.Proof.aj ℝ qq5 qq2131 qq2183)
                                                                            let qq2185 := Cash.Proof.node qq2131 qq2183
                                                                            have qq2186 := Cash.Proof.right1 _ _ _ _ _ qq2184 (@Cash.Proof.aj ℝ qq5 qq2167 qq2185)
                                                                            have qq2187 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq2148 qq2176) (Cash.Proof.node qq2167 qq2185)
                                                                            have qq2188 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq2148 qq2176) qq2186 qq2187
                                                                            have qq2189 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq2151 qq2180 qq2188
                                                                            have qq2190 := @Cash.Proof.aLeaf ℝ qq5 qq1733 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2191 := @Cash.Proof.cLeaf ℝ qq5 qq1733 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2192 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1981)
                                                                            have qq2193 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq65) (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq63) qq414 qq2190
                                                                              (Cash.Proof.left0 _ _ _ _ _ qq2191 qq2192)
                                                                            have qq2194 := @Cash.Proof.cLeaf ℝ qq5 qq1981 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq2195 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1733) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1981) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1733) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq1981) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2191 qq2194 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2196 := Cash.L.negD _ _ 4 qq2195 (Cash.L.packD _ _ qq2193)
                                                                            have qq2197 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1733) rfl
                                                                            have qq2198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq1981) rfl
                                                                            let qq2199 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1981
                                                                            have qq2200 := Cash.Proof.mulL _ _ _ _ _ _ qq2197 qq2198 (@Cash.Proof.aj ℝ qq5 qq1738 qq2199)
                                                                            have qq2201 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq2200 qq2196
                                                                            have qq2202 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq1738 qq2199) Cash.Proof.Kind.eq qq2201
                                                                            have qq2203 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1733) rfl
                                                                            have qq2204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 160000, 0⟩) (⟨80000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1981) rfl
                                                                            let qq2205 := Cash.Proof.leaf ⟨0, 160000, 0⟩ qq1733
                                                                            let qq2206 := Cash.Proof.leaf ⟨80000, 0, 0⟩ qq1981
                                                                            have qq2207 := Cash.Proof.mulL _ _ _ _ _ _ qq2203 qq2204 (@Cash.Proof.aj ℝ qq5 qq2205 qq2206)
                                                                            have qq2208 := @Cash.Proof.aLeaf ℝ qq5 qq572 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2209 := @Cash.Proof.cLeaf ℝ qq5 qq572 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2210 := @Cash.Proof.azl ℝ qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq843)
                                                                            have qq2211 := Cash.L.sqLinked _ _ _ _ _ _ qq568 (@Cash.L.linkAtom ℝ qq5 Cash.L.Rules.realLaw qq98) qq315 qq2208 (Cash.Proof.left0 _ _ _ _ _ qq2209 qq2210)
                                                                            have qq2212 := @Cash.Proof.cLeaf ℝ qq5 qq843 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq2213 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq572) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq843) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq572) (Cash.Proof.leaf
                                                                              ⟨0, 1, 0⟩ qq843) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2209 qq2212 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2214 := Cash.L.negD _ _ 4 qq2213 (Cash.L.packD _ _ qq2211)
                                                                            have qq2215 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq572) rfl
                                                                            have qq2216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq843) rfl
                                                                            let qq2217 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq843
                                                                            have qq2218 := Cash.Proof.mulL _ _ _ _ _ _ qq2215 qq2216 (@Cash.Proof.aj ℝ qq5 qq573 qq2217)
                                                                            have qq2219 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq2218 qq2214
                                                                            have qq2220 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq573 qq2217) Cash.Proof.Kind.eq qq2219
                                                                            have qq2221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 400000000, 0⟩) (⟨0, 400000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq572) rfl
                                                                            have qq2222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 400000000, 0⟩) (⟨200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq843) rfl
                                                                            let qq2223 := Cash.Proof.leaf ⟨0, 400000000, 0⟩ qq572
                                                                            let qq2224 := Cash.Proof.leaf ⟨200000000, 0, 0⟩ qq843
                                                                            have qq2225 := Cash.Proof.mulL _ _ _ _ _ _ qq2221 qq2222 (@Cash.Proof.aj ℝ qq5 qq2223 qq2224)
                                                                            have qq2226 := @Cash.Proof.aLeaf ℝ qq5 qq1703 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2227 := @Cash.Proof.cLeaf ℝ qq5 qq1703 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                            have qq2228 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1703) qq770 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1703) Cash.Proof.z qq770 qq2227
                                                                              (@Cash.Proof.azl ℝ qq5 qq770)
                                                                            have qq2229 := Cash.L.sqLinked _ _ _ _ _ _ qq1699 qq768 qq304 qq2226 qq2228
                                                                            have qq2230 := @Cash.Proof.cLeaf ℝ qq5 qq766 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                            have qq2231 := Cash.Proof.both _ _ _ _ _ _ _ qq2227 qq2230 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2232 := Cash.L.negD _ _ 4 qq2231 (Cash.L.packD _ _ qq2229)
                                                                            have qq2233 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1703) rfl
                                                                            have qq2234 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq5 qq766) rfl
                                                                            let qq2235 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq766
                                                                            have qq2236 := Cash.Proof.mulL _ _ _ _ _ _ qq2233 qq2234 (@Cash.Proof.aj ℝ qq5 qq1704 qq2235)
                                                                            have qq2237 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq5 (⟨1, 0, 1⟩) rfl) qq2236 qq2232
                                                                            have qq2238 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq1704 qq2235) Cash.Proof.Kind.eq qq2237
                                                                            have qq2239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3200000000, 0⟩) (⟨0, 3200000000, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq1703) rfl
                                                                            have qq2240 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3200000000, 0⟩) (⟨1600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq766) rfl
                                                                            let qq2241 := Cash.Proof.leaf ⟨0, 3200000000, 0⟩ qq1703
                                                                            let qq2242 := Cash.Proof.leaf ⟨1600000000, 0, 0⟩ qq766
                                                                            have qq2243 := Cash.Proof.mulL _ _ _ _ _ _ qq2239 qq2240 (@Cash.Proof.aj ℝ qq5 qq2241 qq2242)
                                                                            have qq2244 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq2220 qq2225) (Cash.Proof.heqMul _ _ _ qq2238 qq2243) (@Cash.Proof.left1 ℝ _ qq2223 qq2224 _ _ _
                                                                              (@Cash.Proof.right1 ℝ _ qq2241 qq2242 qq2224 _ _ (@Cash.Proof.aj ℝ _ qq2224 qq2242) (@Cash.Proof.aj ℝ _ qq2241 _)) (@Cash.Proof.aj ℝ _ qq2223 _))
                                                                            have qq2245 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq2202 qq2207) qq2244 (@Cash.Proof.right1 ℝ _ qq2223 _ _ _ _
                                                                              (@Cash.Proof.both ℝ _ qq2205 qq2206 qq2241 _ _ _ _ (@Cash.Proof.ajs ℝ _ qq2205 qq2241) (@Cash.Proof.aj ℝ _ qq2206 _) (@Cash.Proof.aj ℝ _ _ _))
                                                                              (@Cash.Proof.aj ℝ _ qq2223 _))
                                                                            let qq2246 := Cash.Proof.node qq2223 qq2148
                                                                            have qq2247 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq2148 qq2223) (@Cash.Proof.aj ℝ qq5 qq2246 qq2176)
                                                                            let qq2248 := Cash.Proof.node qq2241 qq2205
                                                                            let qq2249 := Cash.Proof.node qq2224 qq2242
                                                                            let qq2250 := Cash.Proof.node qq2206 qq2249
                                                                            let qq2251 := Cash.Proof.node qq2183 qq2250
                                                                            have qq2252 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq2183 qq2250) (@Cash.Proof.aj ℝ qq5 qq2131 qq2251)
                                                                            let qq2253 := Cash.Proof.node qq2167 qq2248
                                                                            let qq2254 := Cash.Proof.node qq2131 qq2251
                                                                            have qq2255 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq2167 qq2248) qq2252 (@Cash.Proof.aj ℝ qq5 qq2253 qq2254)
                                                                            have qq2256 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq2246 qq2176) (Cash.Proof.node qq2253 qq2254)
                                                                            have qq2257 := Cash.Proof.both _ _ _ _ _ _ _ qq2247 qq2255 qq2256
                                                                            have qq2258 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq2189 qq2245 qq2257
                                                                            have qq2259 := @Cash.Proof.aLeaf ℝ qq5 qq451 (⟨0, 1536, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 9728, 0⟩) rfl
                                                                            let qq2260 := Cash.Proof.leaf ⟨0, 9728, 0⟩ qq451
                                                                            have qq2261 := Cash.Proof.right1 _ _ _ _ _ qq2259 (@Cash.Proof.aj ℝ qq5 qq2223 qq2260)
                                                                            let qq2262 := Cash.Proof.node qq2223 qq2260
                                                                            have qq2263 := Cash.Proof.left0 _ _ _ _ _ qq2261 (@Cash.Proof.aj ℝ qq5 qq2262 qq2104)
                                                                            let qq2264 := Cash.Proof.node qq2176 qq2034
                                                                            have qq2265 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq2034 qq2176) (@Cash.Proof.aj ℝ qq5 qq2107 qq2264)
                                                                            let qq2266 := Cash.Proof.node qq2107 qq2264
                                                                            have qq2267 := Cash.Proof.left1 _ _ _ _ _ qq2265 (@Cash.Proof.aj ℝ qq5 qq1959 qq2266)
                                                                            have qq2268 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq2262 qq2104) (Cash.Proof.node qq1959 qq2266)
                                                                            have qq2269 := Cash.Proof.both _ _ _ _ _ _ _ qq2263 qq2267 qq2268
                                                                            have qq2270 := @Cash.Proof.cLeaf ℝ qq5 qq1944 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                            have qq2271 := @Cash.Proof.left0 ℝ _ qq1960 qq1978 qq2131 Cash.Proof.z qq1978 qq2270 (@Cash.Proof.azl ℝ qq5 qq1978)
                                                                            let qq2272 := Cash.Proof.node qq1978 qq2037
                                                                            have qq2273 := @Cash.Proof.left0 ℝ _ qq2044 qq2037 qq2131 qq1978 qq2272 qq2271 (@Cash.Proof.aj ℝ qq5 qq1978 qq2037)
                                                                            have qq2274 := Cash.Proof.left0 _ _ _ _ _ qq2273 (@Cash.Proof.aj ℝ qq5 qq2272 qq2076)
                                                                            let qq2275 := Cash.Proof.node qq2272 qq2076
                                                                            have qq2276 := Cash.Proof.left1 _ _ _ _ _ qq2274 (@Cash.Proof.aj ℝ qq5 qq2097 qq2275)
                                                                            have qq2277 := @Cash.Proof.cLeaf ℝ qq5 qq1981 (⟨0, 80000, 0⟩) (⟨80000, 0, 0⟩) rfl
                                                                            have qq2278 := @Cash.Proof.right0 ℝ _ qq2206 qq2249 qq1989 Cash.Proof.z qq2249 qq2277 (@Cash.Proof.azl ℝ qq5 qq2249)
                                                                            let qq2279 := Cash.Proof.node qq2183 qq2249
                                                                            have qq2280 := @Cash.Proof.right1 ℝ _ qq2183 qq2250 qq1989 qq2249 qq2279 qq2278 (@Cash.Proof.aj ℝ qq5 qq2183 qq2249)
                                                                            let qq2281 := Cash.Proof.node qq2097 qq2275
                                                                            have qq2282 := Cash.Proof.both _ _ _ _ _ _ _ qq2276 qq2280 (@Cash.Proof.aj ℝ qq5 qq2281 qq2279)
                                                                            let qq2283 := Cash.Proof.node qq1977 qq2167
                                                                            have qq2284 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1977 qq2167) (@Cash.Proof.aj ℝ qq5 qq2283 qq1882)
                                                                            let qq2285 := Cash.Proof.node qq2283 qq1882
                                                                            have qq2286 := Cash.Proof.right0 _ _ _ _ _ qq2284 (@Cash.Proof.aj ℝ qq5 qq2285 qq2248)
                                                                            have qq2287 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq2285 qq2248) (Cash.Proof.node qq2281 qq2279)
                                                                            have qq2288 := Cash.Proof.both _ _ _ _ _ _ _ qq2286 qq2282 qq2287
                                                                            have qq2289 := Cash.Proof.both _ _ _ _ _ _ _ qq2269 qq2288 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq2290 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq2115 qq2258 qq2289
                                                                            have qq2291 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) qq2223
                                                                            let qq2292 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) qq2223
                                                                            have qq2293 := Cash.Proof.right0 _ _ _ _ _ qq2291 (@Cash.Proof.aj ℝ qq5 qq2292 qq2260)
                                                                            let qq2294 := Cash.Proof.node qq2292 qq2260
                                                                            have qq2295 := Cash.Proof.left0 _ _ _ _ _ qq2293 (@Cash.Proof.aj ℝ qq5 qq2294 qq1729)
                                                                            let qq2296 := Cash.Proof.node qq1862 qq1617
                                                                            have qq2297 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1617 qq1862) (@Cash.Proof.aj ℝ qq5 qq2296 qq2074)
                                                                            have qq2298 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq2294 qq1729) (Cash.Proof.node qq2296 qq2074)
                                                                            have qq2299 := Cash.Proof.both _ _ _ _ _ _ _ qq2295 qq2297 qq2298
                                                                            let qq2300 := Cash.Proof.node qq1959 qq1635
                                                                            have qq2301 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq1635 qq1959) (@Cash.Proof.aj ℝ qq5 qq2300 qq645)
                                                                            let qq2302 := Cash.Proof.node qq2300 qq645
                                                                            have qq2303 := Cash.Proof.left0 _ _ _ _ _ qq2301 (@Cash.Proof.aj ℝ qq5 qq2302 qq1820)
                                                                            let qq2304 := Cash.Proof.node qq2302 qq1820
                                                                            have qq2305 := Cash.Proof.left0 _ _ _ _ _ qq2303 (@Cash.Proof.aj ℝ qq5 qq2304 qq1755)
                                                                            let qq2306 := Cash.Proof.node qq1599 qq1903
                                                                            have qq2307 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq5 qq1599 qq1903) (@Cash.Proof.aj ℝ qq5 qq2106 qq2306)
                                                                            let qq2308 := Cash.Proof.node qq2106 qq2306
                                                                            have qq2309 := Cash.Proof.right0 _ _ _ _ _ qq2307 (@Cash.Proof.aj ℝ qq5 qq2308 qq2264)
                                                                            have qq2310 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq2304 qq1755) (Cash.Proof.node qq2308 qq2264)
                                                                            have qq2311 := Cash.Proof.both _ _ _ _ _ _ _ qq2305 qq2309 qq2310
                                                                            have qq2312 := Cash.Proof.both _ _ _ _ _ _ _ qq2299 qq2311 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq2313 := @Cash.Proof.cLeaf ℝ qq5 qq1544 (⟨20000, 0, 0⟩) (⟨0, 20000, 0⟩) rfl
                                                                            have qq2314 := @Cash.Proof.cLeaf ℝ qq5 qq1530 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                                                            have qq2315 := @Cash.Proof.azr ℝ qq5 (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                            have qq2316 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2314 qq2315) qq2313 qq2315
                                                                            have qq2317 := @Cash.Proof.cLeaf ℝ qq5 qq1641 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
                                                                            have qq2318 := @Cash.Proof.left1 ℝ _ qq1636 qq1647 qq1882 Cash.Proof.z qq1636 qq2317 (@Cash.Proof.azr ℝ qq5 qq1636)
                                                                            have qq2319 := @Cash.Proof.left1 ℝ _ qq1618 qq1655 qq1882 qq1636 (Cash.Proof.node qq1618 qq1636) qq2318 (@Cash.Proof.aj ℝ qq5 qq1618 qq1636)
                                                                            have qq2320 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node qq1618 qq1636)
                                                                            have qq2321 := Cash.Proof.both _ _ _ _ _ _ _ qq2316 qq2319 qq2320
                                                                            have qq2322 := @Cash.Proof.cLeaf ℝ qq5 qq1703 (⟨3200000000, 0, 0⟩) (⟨0, 3200000000, 0⟩) rfl
                                                                            have qq2323 := @Cash.Proof.left1 ℝ _ qq1802 qq1709 qq2241 Cash.Proof.z qq1802 qq2322 (@Cash.Proof.azr ℝ qq5 qq1802)
                                                                            have qq2324 := @Cash.Proof.cLeaf ℝ qq5 qq1733 (⟨160000, 0, 0⟩) (⟨0, 160000, 0⟩) rfl
                                                                            have qq2325 := @Cash.Proof.left1 ℝ _ qq1730 qq1756 qq2205 Cash.Proof.z qq1730 qq2324 (@Cash.Proof.azr ℝ qq5 qq1730)
                                                                            have qq2326 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node qq1730 qq1756) qq1804 qq2205 qq1730 (Cash.Proof.node qq1730 qq1804) qq2325
                                                                              (@Cash.Proof.aj ℝ qq5 qq1730 qq1804)
                                                                            have qq2327 := @Cash.Proof.aj ℝ qq5 qq1802 (Cash.Proof.node qq1730 qq1804)
                                                                            have qq2328 := Cash.Proof.both _ _ _ _ _ _ _ qq2323 qq2326 qq2327
                                                                            have qq2329 := Cash.Proof.both _ _ _ _ _ _ _ qq2321 qq2328 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq2330 := @Cash.Proof.cLeaf ℝ qq5 qq1700 (⟨0, 6400000000, 0⟩) (⟨6400000000, 0, 0⟩) rfl
                                                                            have qq2331 := @Cash.Proof.cLeaf ℝ qq5 qq1762 (⟨0, 25600000000, 0⟩) (⟨25600000000, 0, 0⟩) rfl
                                                                            have qq2332 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ qq1762) qq1935 qq1783 Cash.Proof.z qq1935 qq2331 (@Cash.Proof.azl ℝ qq5 qq1935)
                                                                            have qq2333 := Cash.Proof.both _ _ _ _ _ _ _ qq2330 qq2332 (@Cash.Proof.azl ℝ qq5 qq1935)
                                                                            have qq2334 := @Cash.Proof.cLeaf ℝ qq5 qq1541 (⟨0, 40000, 0⟩) (⟨40000, 0, 0⟩) rfl
                                                                            have qq2335 := @Cash.Proof.right0 ℝ _ qq1988 qq2009 qq1551 Cash.Proof.z qq2009 qq2334 (@Cash.Proof.azl ℝ qq5 qq2009)
                                                                            have qq2336 := @Cash.Proof.cLeaf ℝ qq5 qq1734 (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) rfl
                                                                            have qq2337 := @Cash.Proof.both ℝ _ qq1551 qq1757 qq2014 qq2035 qq2009 Cash.Proof.z qq2009 qq2335 qq2336 (@Cash.Proof.azr ℝ qq5 qq2009)
                                                                            let qq2338 := Cash.Proof.node qq1978 qq2009
                                                                            have qq2339 := @Cash.Proof.right1 ℝ _ qq1978 qq2037 qq1838 qq2009 qq2338 qq2337 (@Cash.Proof.aj ℝ qq5 qq1978 qq2009)
                                                                            have qq2340 := @Cash.Proof.right0 ℝ _ qq2272 qq2076 qq1838 qq2338 (Cash.Proof.node qq2338 qq2076) qq2339 (@Cash.Proof.aj ℝ qq5 qq2338 qq2076)
                                                                            have qq2341 := @Cash.Proof.aj ℝ qq5 qq1935 (Cash.Proof.node qq2338 qq2076)
                                                                            have qq2342 := Cash.Proof.both _ _ _ _ _ _ _ qq2333 qq2340 qq2341
                                                                            have qq2343 := @Cash.Proof.cLeaf ℝ qq5 qq1638 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
                                                                            have qq2344 := @Cash.Proof.right1 ℝ _ qq1078 qq2149 qq1648 Cash.Proof.z qq1078 qq2343 (@Cash.Proof.azr ℝ qq5 qq1078)
                                                                            have qq2345 := @Cash.Proof.cLeaf ℝ qq5 qq435 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
                                                                            have qq2346 := @Cash.Proof.right0 ℝ _ qq2168 qq2177 qq1811 Cash.Proof.z qq2177 qq2345 (@Cash.Proof.azl ℝ qq5 qq2177)
                                                                            have qq2347 := @Cash.Proof.both ℝ _ qq1648 qq1811 qq2181 qq2182 qq1078 qq2177 (Cash.Proof.node qq1078 qq2177) qq2344 qq2346 (@Cash.Proof.aj ℝ qq5 qq1078 qq2177)
                                                                            have qq2348 := @Cash.Proof.aj ℝ qq5 (Cash.Proof.node qq1078 qq2177) qq2249
                                                                            have qq2349 := Cash.Proof.both _ _ _ _ _ _ _ qq2342 (Cash.Proof.right0 _ _ _ _ _ qq2347 qq2348) (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq2350 := Cash.Proof.both _ _ _ _ _ _ _ qq2329 qq2349 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq2351 := Cash.Proof.both _ _ _ _ _ _ _ qq2312 qq2350 (@Cash.Proof.aj ℝ _ _ _)
                                                                            have qq2352 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1846 qq2290 qq2351
                                                                            have qq2353 := @Cash.Proof.cLeaf ℝ qq5 qq451 (⟨9728, 0, 0⟩) (⟨0, 9728, 0⟩) rfl
                                                                            have qq2354 := @Cash.Proof.cLeaf ℝ qq5 Cash.Proof.eps (⟨547206009595177582129920000, 0, 17856⟩) (⟨0, 547206009595177582129920000, 17856⟩) rfl
                                                                            have qq2355 := @Cash.Proof.cLeaf ℝ qq5 qq572 (⟨400000000, 0, 0⟩) (⟨0, 400000000, 0⟩) rfl
                                                                            have qq2356 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨547206009595177582129920000, 0, 17856⟩ Cash.Proof.eps) qq578 (Cash.Proof.leaf
                                                                              ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) qq2223 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2354 qq2355 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2357 := Cash.Proof.both _ _ _ _ _ _ _ qq2356 qq2353 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2358 := @Cash.Proof.cLeaf ℝ qq5 qq595 (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) rfl
                                                                            have qq2359 := @Cash.Proof.both ℝ _ qq1470 qq610 qq2294 qq1729 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2357 qq2358 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2360 := @Cash.Proof.cLeaf ℝ qq5 qq630 (⟨12800000000, 0, 0⟩) (⟨0, 12800000000, 0⟩) rfl
                                                                            have qq2361 := @Cash.Proof.cLeaf ℝ qq5 qq706 (⟨1280000, 0, 0⟩) (⟨0, 1280000, 0⟩) rfl
                                                                            have qq2362 := @Cash.Proof.both ℝ _ qq636 qq712 qq1862 qq1617 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2360 qq2361 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2363 := @Cash.Proof.cLeaf ℝ qq5 qq857 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                                                            have qq2364 := @Cash.Proof.both ℝ _ qq1464 qq863 qq2296 qq2074 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2362 qq2363 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2365 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq1470 qq610) (Cash.Proof.node qq1464 qq863) (Cash.Proof.node qq2294 qq1729)
                                                                              (Cash.Proof.node qq2296 qq2074) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2359 qq2364 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2366 := @Cash.Proof.cLeaf ℝ qq5 qq934 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                                                            have qq2367 := @Cash.Proof.cLeaf ℝ qq5 qq945 (⟨102400000000, 0, 0⟩) (⟨0, 102400000000, 0⟩) rfl
                                                                            have qq2368 := @Cash.Proof.both ℝ _ qq940 qq965 qq1959 qq1635 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2366 qq2367 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2369 := @Cash.Proof.both ℝ _ qq985 qq980 qq2300 qq645 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2368 qq1789 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2370 := @Cash.Proof.cLeaf ℝ qq5 qq229 (⟨844800000000, 0, 0⟩) (⟨0, 844800000000, 0⟩) rfl
                                                                            have qq2371 := @Cash.Proof.both ℝ _ qq986 qq1478 qq2302 qq1820 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2369 qq2370 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2372 := @Cash.Proof.cLeaf ℝ qq5 qq333 (⟨160000, 0, 0⟩) (⟨0, 160000, 0⟩) rfl
                                                                            have qq2373 := Cash.Proof.left1 _ _ _ _ _ qq2372 (@Cash.Proof.azr ℝ qq5 qq11)
                                                                            have qq2374 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq986 qq1478) (Cash.Proof.node qq11 qq1482) qq2304 qq1755 Cash.Proof.z qq11 qq11 qq2371 qq2373
                                                                              (@Cash.Proof.azl ℝ qq5 qq11)
                                                                            have qq2375 := @Cash.Proof.cLeaf ℝ qq5 qq1163 (⟨51200000000, 0, 0⟩) (⟨0, 51200000000, 0⟩) rfl
                                                                            have qq2376 := @Cash.Proof.cLeaf ℝ qq5 qq1193 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                                                            have qq2377 := @Cash.Proof.cLeaf ℝ qq5 qq185 (⟨32000000000000, 0, 0⟩) (⟨0, 32000000000000, 0⟩) rfl
                                                                            have qq2378 := @Cash.Proof.both ℝ _ qq1212 qq1226 qq1599 qq1903 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2376 qq2377 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2379 := @Cash.Proof.both ℝ _ qq1188 qq1230 qq2106 qq2306 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2375 qq2378 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2380 := @Cash.Proof.cLeaf ℝ qq5 qq1312 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                                                            have qq2381 := @Cash.Proof.cLeaf ℝ qq5 qq1368 (⟨320000, 0, 0⟩) (⟨0, 320000, 0⟩) rfl
                                                                            have qq2382 := @Cash.Proof.both ℝ _ qq1336 qq1374 qq2176 qq2034 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2380 qq2381 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2383 := @Cash.Proof.both ℝ _ qq1433 (Cash.Proof.node qq1336 qq1374) qq2308 qq2264 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2379 qq2382
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2384 := Cash.Proof.both _ _ _ _ _ _ _ qq2374 qq2383 (@Cash.Proof.azr ℝ qq5 qq11)
                                                                            have qq2385 := Cash.Proof.both _ _ _ _ _ _ _ qq2365 qq2384 (@Cash.Proof.azl ℝ qq5 qq11)
                                                                            have qq2386 := @Cash.Proof.cLeaf ℝ qq5 qq789 (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
                                                                            have qq2387 := @Cash.Proof.cLeaf ℝ qq5 qq627 (⟨0, 25600000000, 0⟩) (⟨25600000000, 0, 0⟩) rfl
                                                                            have qq2388 := @Cash.Proof.right0 ℝ _ qq1782 qq14 qq637 Cash.Proof.z qq14 qq2387 (@Cash.Proof.azl ℝ qq5 qq14)
                                                                            have qq2389 := @Cash.Proof.both ℝ _ qq805 qq637 qq1730 qq1804 Cash.Proof.z qq14 qq14 qq2386 qq2388 (@Cash.Proof.azl ℝ qq5 qq14)
                                                                            have qq2390 := @Cash.Proof.cLeaf ℝ qq5 qq437 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
                                                                            have qq2391 := @Cash.Proof.cLeaf ℝ qq5 qq1006 (⟨0, 204800000000, 0⟩) (⟨204800000000, 0, 0⟩) rfl
                                                                            have qq2392 := @Cash.Proof.both ℝ _ qq590 qq1014 (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq437) qq1695 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2390 qq2391
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2393 := Cash.Proof.both _ _ _ _ _ _ _ qq2392 qq2389 (@Cash.Proof.azl ℝ qq5 qq14)
                                                                            have qq2394 := @Cash.Proof.cLeaf ℝ qq5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                              (⟨0, 789451397025344000000000000, 17856⟩) (⟨789451397025344000000000000, 0, 17856⟩) rfl
                                                                            have qq2395 := @Cash.Proof.cLeaf ℝ qq5 qq1365 (⟨0, 640000, 0⟩) (⟨640000, 0, 0⟩) rfl
                                                                            have qq2396 := @Cash.Proof.cLeaf ℝ qq5 qq1164 (⟨0, 51200000000, 0⟩) (⟨51200000000, 0, 0⟩) rfl
                                                                            have qq2397 := @Cash.Proof.both ℝ _ qq1375 qq1189 qq1618 qq1636 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2395 qq2396 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2398 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 789451397025344000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1404 (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                              ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node qq1618 qq1636) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2394 qq2397
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2399 := Cash.Proof.both _ _ _ _ _ _ _ qq2398 qq2393 (@Cash.Proof.azl ℝ qq5 qq14)
                                                                            have qq2400 := @Cash.Proof.cLeaf ℝ qq5 qq1298 (⟨0, 8000000000000, 0⟩) (⟨8000000000000, 0, 0⟩) rfl
                                                                            have qq2401 := @Cash.Proof.cLeaf ℝ qq5 qq679 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                                                            have qq2402 := @Cash.Proof.cLeaf ℝ qq5 qq854 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                                                                            have qq2403 := @Cash.Proof.both ℝ _ qq689 qq864 qq1978 qq2009 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2401 qq2402 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2404 := @Cash.Proof.cLeaf ℝ qq5 qq1116 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                                                            have qq2405 := @Cash.Proof.both ℝ _ qq899 qq1126 qq2338 qq2076 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2403 qq2404 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2406 := @Cash.Proof.both ℝ _ qq1306 qq1501 qq1935 (Cash.Proof.node qq2338 qq2076) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2400 qq2405
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2407 := @Cash.Proof.cLeaf ℝ qq5 qq973 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                            have qq2408 := @Cash.Proof.both ℝ _ qq1077 qq981 qq1078 qq2177 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1076 qq2407 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2409 := @Cash.Proof.cLeaf ℝ qq5 qq843 (⟨0, 200000000, 0⟩) (⟨200000000, 0, 0⟩) rfl
                                                                            have qq2410 := @Cash.Proof.cLeaf ℝ qq5 qq766 (⟨0, 1600000000, 0⟩) (⟨1600000000, 0, 0⟩) rfl
                                                                            have qq2411 := @Cash.Proof.both ℝ _ qq851 qq784 qq2224 qq2242 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2409 qq2410 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2412 := @Cash.Proof.both ℝ _ qq1155 qq876 (Cash.Proof.node qq1078 qq2177) qq2249 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2408 qq2411
                                                                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2413 := Cash.Proof.both _ _ _ _ _ _ _ qq2406 qq2412 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                                                                            have qq2414 := Cash.Proof.both _ _ _ _ _ _ _ qq2399 qq2413 (@Cash.Proof.azr ℝ qq5 qq14)
                                                                            have qq2415 := Cash.Proof.both _ _ _ _ _ _ _ qq2385 qq2414 (@Cash.Proof.aj ℝ qq5 qq11 qq14)
                                                                            have qq2418 := fun (qq1 : (¬qq3 ^ 5 ≤ qq3 :)) => have qq663 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq658 qq661 qq662)
                                                                              (@Cash.Proof.negLE ℝ _ _ qq3 qq1) :); have qq670 := (fun (qq640 : Cash.L.D qq646 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq647 qq664 qq666 qq668 _ 1 1 _
                                                                              (@Cash.L.topD ℝ qq5 qq641) (Cash.L.packD _ _ qq649) (Cash.L.packD _ _ qq663) qq640 (@Eq.refl Bool true) :);
                                                                              have qq671 := (@Cash.L.unpackD ℝ qq5 qq646 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq670) :); have qq677 := (Cash.Proof.hmul _ _ _ _ _ qq671 (@Cash.Proof.hpos ℝ qq5
                                                                              (⟨1, 0, 3⟩) rfl) qq676 :); have qq678 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq639 qq677 (@Cash.Proof.left0 ℝ _ qq636 qq637 _ _ _
                                                                              (@Cash.Proof.right0 ℝ _ qq674 qq675 qq636 _ _ (@Cash.Proof.aj ℝ _ qq636 qq674) (@Cash.Proof.aj ℝ _ _ qq675)) (@Cash.Proof.aj ℝ _ _ qq637)) :);
                                                                              have qq762 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq678 qq751 qq761 :);
                                                                              have qq905 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq762 qq881 (Cash.Proof.both _ _ _ _ _ _ _ qq898 qq903 qq904) :);
                                                                              have qq930 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq624 qq905 (Cash.Proof.both _ _ _ _ _ _ _ qq923 qq928 qq929) :);
                                                                              have qq1509 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq930 qq1453 qq1508 :);
                                                                              have qq2416 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1509 qq2352 qq2415 :);
                                                                              have qq2417 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq552 qq2416 (@Cash.Proof.both ℝ _ _ qq551 qq11 qq14 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq10 _ _
                                                                              (@Eq.refl Bool true)) qq1791 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) :); (Cash.Proof.hfalse qq2417 :)
                                                                            exact Classical.byContradiction qq2418)))
  · rw [Arrow.face,k.solo (.gate a) x fresh]
    exact ((Hw_mem x F.good d' m).trans (t.spring_open _).rate).ge.trans
      (le_add_of_nonneg_right (show 0 ≤ t.s from by (set_option backward.isDefEq.respectTransparency false in
                                                     have qq2 := And.right (And.right (And.right (Dial.pay t.toDial)))
                                                     have qq3 := And.right (And.right (And.right (And.right qq2)))
                                                     let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                     have qq5 := @Cash.Proof.certify _ qq4 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.right qq3)
                                                     have qq6 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre t.s 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 t.s) qq6
                                                     have qq8 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t.s 1 Cash.Proof.eps))
                                                     have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq7 qq8
                                                     have qq11 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre t.s 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have qq13 := fun (qq1 : ¬0 ≤ t.s) => have qq10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq9 (Cash.Proof.negLE _ _ _ qq1) :); have qq12 := (Cash.L.intersect _ 1 2
                                                       (Cash.L.packD _ _ qq5) (Cash.L.negD _ _ 1 qq11 (Cash.L.packD _ _ qq10)) :); (Cash.L.botD _ qq12 :)
                                                     exact Classical.byContradiction qq13)))

/-- Activation from mic entropy floor. -/
lemma active (sp : Spirit (t.space r)) {tol} (nn : 0 ≤ tol)
    (h : Housing.Ready t.toEnv t.stock tol a) :
    Active (t.lyr r p) (tol*(t.S r).vol + t.s) (.gate a) := by
  apply festival _ sp h nn F.good k.live k.rich
  intro x fresh
  rw [Arrow.face,k.solo (.gate a) x fresh]
  change _ ≤ Hw _ _ _ (t.wave _ (fix a) x.sym)
  rw [fix,if_pos h.gate]
  exact le_rfl
