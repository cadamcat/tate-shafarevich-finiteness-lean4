-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Cash.Company

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Deck Test)
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv

variable {t : Script} {r : Shard}

section
variable {W W' : Type*} {α : W → Type} {β : W' → Type} {K : Gems.Clock}
variable {I Ω : Type} [Fintype I] {l l' : I → W}
variable (p : Db α K)

abbrev siteCtx (l : I → W) (e : Ω ≃ ∀ i, α (l i)) : Ctx α where
  I := I
  slot := l
  Ω := Ω
  symbols := e

lemma site_eq {e : Ω ≃ ∀ i, α (l i)} {e' : Ω ≃ ∀ i, α (l' i)}
    (h : ∀ i, l i = l' i)
    (k : ∀ i x, cast (congrArg α (h i)) (e x i) = e' x i)
    (v s u) :
    p ⟨siteCtx l e, v, s, u⟩ = p ⟨siteCtx l' e', v, s, u⟩ := by
  cases funext h
  cases show e = e' from Equiv.ext (fun x => funext fun i => k i x)
  rfl

lemma site_prod (m : Rename β α) (c d : Ctx β) (v s u) :
    p ⟨(m.ctx c).prod (m.ctx d), v, s, u⟩ =
      p ⟨m.ctx (c.prod d), v, s, u⟩ :=
  site_eq p (l := ((m.ctx c).prod (m.ctx d)).slot)
    (l' := (m.ctx (c.prod d)).slot) (by intro i; cases i <;> rfl)
    (by intro i x; cases i <;> rfl) v s u

end

namespace Cast
variable (x : Cast t r)

abbrev raw (c : Ctx (t.cat r).Sym) :=
  (Deck.mk (x.cues c) 0 (x.messages c))

lemma raw_single (s) : x.raw (.single _ s) = (x.packet s).deck := by
  refine Deck.reindex _ _ (.refl _)
    { toFun := fun w => w ()
      invFun := fun v _ => v
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)

lemma raw_prod (c d : Ctx (t.cat r).Sym) :
    x.raw (c.prod d) = (x.raw c).prod (x.raw d) := by
  rw [raw,raw,raw,Deck.prod_mk]
  let e : (x.cues (c.prod d)).Ω ≃ (x.cues c).Ω × (x.cues d).Ω :=
    Equiv.sumPiEquivProdPi
      (fun i => ((x.packet ((c.prod d).slot i)).desk.1))
  refine Deck.reindex _ _ (.refl _) e ?_ ?_ ?_ (fun _ => rfl)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> intro <;> rfl
  · intro i; cases i <;> rfl

lemma physical_ent (c : Ctx (t.cat r).Sym) {A : Type} (f : c.Ω → A) :
    x.physical.ent c f = ((x.raw c).push f).ent / t.E r := by
  rw [raw,Deck.push_mk,Deck.ent_mk]
  simp only [Db.ent,physical,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  have e := Kit.cold_scale (x.cues c) 0 (Test.exact 1 (f ∘ x.messages c)) t.n_pos.le
  calc
    _ = (t.n : ℝ) * (x.cues c).ent (f ∘ x.messages c) / t.Z r :=
      congrArg (· / t.Z r) e
    _ = _ := by
      rw [Stage.Z]
      field_simp [t.n_pos.ne']

lemma physical_rate (s) : x.physical.rate s = x.rate s := by
  rw [Db.rate,physical_ent,raw_single]
  rw [Deck.push_id, Flow.Packet.ent_deck]

end Cast

namespace Script.Play
variable (q : Play t r) (j : t.J)

abbrev role (t : Script) (j : t.J) (r : Shard) : Ctx (t.cat r).Sym :=
  .single _ (.key (.win j))

abbrev fog := (q.cast.award j).noise.ctx

lemma role_raw : q.cast.raw (role t j r) = (q.win j).pile :=
  q.cast.raw_single _

lemma fog_raw : q.cast.raw (q.fog j) = (q.m.bill j).haze := by
  rw [Bill.haze_stack]
  rfl

lemma ray_price (i) :
    q.cast.physical.ent ((role t j r).prod (q.fog j))
      (fun z u => (q.cast.award j).test i (z.1 u,z.2 u))
      = (q.m.bill j).receipt.ask i (q.win j) := by
  rw [Cast.physical_ent,Cast.raw_prod,role_raw,fog_raw,Receipt.ask,← Bill.eat_deck]
  rfl

set_option maxHeartbeats 4000000 in
lemma role_small : (role t j r).size ≤ t.I.M ^ 5 := by
  change Fintype.card Unit ≤ _
  rw [Fintype.card_unit]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := t.I
   let q3 := q2.M ^ 5
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 : ℝ := Nat.cast q2.M
   let q9 := Cash.Proof.pre q6 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q12 : ℝ := Nat.cast q2.G
   let q13 := Cash.Proof.pre q12 64 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q21 := Cash.Proof.pre q12 1 Cash.Proof.eps
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   let q24 := q2.L
   let q25 := Cash.Proof.pre q24 32 Cash.Proof.eps
   let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
   let q32 := Cash.Proof.pre q24 1 Cash.Proof.eps
   let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q34 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q36 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q37 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q34 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q35 q36
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q39 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   have q40 := Cash.L.assemble _ _ _ _ _ _ q37 q37 (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl) q38 q39
   have q41 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q43 := Cash.L.assemble _ _ _ _ _ _ q40 q41 (@Cash.Proof.hpos ℝ q5 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨15625, 0, 0⟩) rfl) q42 (@Cash.Proof.ajs ℝ _ _ _)
   have q44 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q45 := Cash.Proof.left0 _ _ _ _ _ q44 (@Cash.Proof.azl ℝ q5 q33)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q47 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
   have q48 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl) q46 q47
   have q49 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
   have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 1000000) q49
   have q51 := @Cash.Proof.ajs ℝ q5 q33 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
   have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q24) q50 q51
   have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (And.left (Dial.pay t.toDial))
   have q54 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q33 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q32) Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q54
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q5 q32) (@Eq.refl Bool true)
   let q58 := Cash.Proof.leaf ⟨0, 1, 999999⟩ q32
   have q59 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q58
   have q60 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q56 q57 q59) (Cash.L.negD _ _ 5 q55 (Cash.L.packD _ _ q53))
   have q61 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   let q63 := Cash.Proof.leaf ⟨1, 0, 999999⟩ q32
   have q64 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q63 Cash.Proof.z Cash.Proof.z Cash.Proof.z q61 q62 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q32) rfl
   have q67 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q33
   have q68 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q63 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q33 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1000000, 0⟩ Cash.Proof.eps) q33) q65 q66 q67
   have q69 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨1000000, 0, 0⟩) rfl) q68 (Cash.L.negD _ _ _ q64 q60)
   have q70 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   let q72 := Cash.Proof.pre (Cash.L.Lg q33) 1 Cash.Proof.eps
   have q73 := @Cash.Proof.cLeaf ℝ q5 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q74 := Cash.Proof.both _ _ _ _ _ _ _ q71 q73 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q75 := Cash.Proof.both _ _ _ _ _ _ _ q70 q74 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q76 := @Cash.L.topD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)))
   have q78 := fun (q31 : Cash.L.D q33 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q33) q43 q45 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 q31 q48 q69 (Cash.L.negD _ _ _ q75 q76) rfl
   have q80 := fun (q30 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q24 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q24 _ _ _ 1 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q78) (Cash.L.refute _ _ q78) q30 rfl
   have q82 := fun (q29 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q24 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q24 _ _ _ 2 2
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q80) (Cash.L.refute _ _ q80) q29 rfl
   have q84 := fun (q28 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q24 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q24 _ _ _ 4 4
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q82) (Cash.L.refute _ _ q82) q28 rfl
   have q86 := fun (q27 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q24 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q24 _ _ _ 8 8
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q84) (Cash.L.refute _ _ q84) q27 rfl
   have q88 := fun (q23 : Cash.L.D q26 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q25 _ _ _ (@Cash.Proof.preB ℝ _ q24 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q86)
     (Cash.L.refute _ _ q86) q23 rfl
   have q89 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 q24)
   have q90 := Cash.Proof.preB q24 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
   have q92 := Cash.Proof.preB q24 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
   have q94 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q89 q91) q93
   have q95 := Cash.Proof.preB q24 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
   have q97 := Cash.Proof.preB q24 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
   have q99 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q94 q96) q98
   have q100 := Cash.Proof.preB q24 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
   have q102 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
   have q104 := @Cash.Proof.normNeg ℝ _ (q24 ^ 32) q26 q103 (Cash.Proof.powDouble _ _ _ _ q99 q101) q102
   have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q12) q104 (@Cash.Proof.ajs ℝ q5 q22 q103)
   have q106 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q105 (And.left (And.right (Dial.pay t.toDial)))
   have q107 := @Cash.Proof.cLeaf ℝ q5 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q108 := @Cash.Proof.cLeaf ℝ q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q109 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q110 := @Cash.Proof.both ℝ _ q103 q22 q26 q109 Cash.Proof.z Cash.Proof.z Cash.Proof.z q107 q108 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q111 := @Cash.Proof.cLeaf ℝ q5 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q112 := @Cash.Proof.both ℝ _ q26 q109 q103 q22 Cash.Proof.z Cash.Proof.z Cash.Proof.z q102 q111 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q113 := Cash.L.negD _ _ 6 q112 (Cash.L.negD _ _ 5 q110 (Cash.L.packD _ _ q106))
   have q114 := @Cash.Proof.left0 ℝ _ q103 q22 q26 Cash.Proof.z q22 q107 (@Cash.Proof.azl ℝ q5 q22)
   let q115 := Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps
   have q116 := @Cash.Proof.cLeaf ℝ q5 q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q117 := Cash.Proof.pre (Cash.L.Lg q22) 1 Cash.Proof.eps
   let q118 := Cash.Proof.leaf ⟨1, 0, 0⟩ q117
   have q119 := Cash.Proof.left0 _ _ _ _ _ q116 (@Cash.Proof.azl ℝ q5 q118)
   have q120 := @Cash.Proof.cLeaf ℝ q5 q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q121 := @Cash.Proof.cLeaf ℝ q5 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q115
   let q123 := Cash.Proof.leaf ⟨0, 1, 0⟩ q117
   have q124 := @Cash.Proof.both ℝ _ q122 q123 (Cash.Proof.leaf ⟨0, 1, 0⟩ q115) q118 Cash.Proof.z Cash.Proof.z Cash.Proof.z q120 q121 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q125 := Cash.L.negD _ _ _ q124 (@Cash.L.topD ℝ q5 (Cash.Proof.node q122 q123))
   have q127 := fun (q20 : Cash.L.D q22 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q22) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q26) q114 q119 _ _ 5 7 q20 (Cash.L.refute _ _ q88) q113 q125
     (@Eq.refl Bool true)
   have q129 := fun (q19 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q12 _ _ _ 1 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q127) (Cash.L.refute _ _ q127) q19 rfl
   have q131 := fun (q18 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q12 _ _ _ 2 2
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q129) (Cash.L.refute _ _ q129) q18 rfl
   have q133 := fun (q17 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q12 _ _ _ 4 4
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q131) (Cash.L.refute _ _ q131) q17 rfl
   have q135 := fun (q16 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q12 _ _ _ 8 8
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q133) (Cash.L.refute _ _ q133) q16 rfl
   have q137 := fun (q15 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 32 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q12 _ _ _ 16 16
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q135) (Cash.L.refute _ _ q135) q15 rfl
   have q139 := fun (q11 : Cash.L.D q14 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q13 _ _ _ (@Cash.Proof.preB ℝ _ q12 _ _ _ 32 32 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q137)
     (Cash.L.refute _ _ q137) q11 rfl
   have q140 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 q12)
   have q141 := Cash.Proof.preB q12 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q141 rfl
   have q143 := Cash.Proof.preB q12 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q143 rfl
   have q145 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q140 q142) q144
   have q146 := Cash.Proof.preB q12 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 rfl
   have q148 := Cash.Proof.preB q12 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
   have q150 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q145 q147) q149
   have q151 := Cash.Proof.preB q12 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
   have q153 := Cash.Proof.preB q12 _ _ _ 32 32 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 rfl
   have q155 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q150 q152) q154
   have q156 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q157 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   have q158 := @Cash.Proof.normNeg ℝ _ (q12 ^ 64) q14 q157 q155 q156
   have q159 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) q158 (@Cash.Proof.ajs ℝ q5 q10 q157)
   have q160 := And.left (And.right (And.right (Dial.pay t.toDial)))
   have q161 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q159 q160
   have q162 := @Cash.Proof.cLeaf ℝ q5 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q163 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q164 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q165 := @Cash.Proof.both ℝ _ q157 q10 q14 q164 Cash.Proof.z Cash.Proof.z Cash.Proof.z q162 q163 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q166 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q167 := @Cash.Proof.left1 ℝ _ q14 q164 q10 Cash.Proof.z q14 q166 (@Cash.Proof.azr ℝ q5 q14)
   let q168 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
   have q169 := @Cash.Proof.cLeaf ℝ q5 q168 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q170 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps)
   have q171 := Cash.Proof.left1 _ _ _ _ _ q169 (@Cash.Proof.azr ℝ q5 q170)
   have q172 := @Cash.L.topD ℝ q5 (Cash.Proof.node q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ q168))
   have q174 := fun (q8 : Cash.L.D q10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q14) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q10) q167 q171 _ _ 6 _ (Cash.L.refute _ _ q139) q8
     (Cash.L.negD _ _ 5 q165 (Cash.L.packD _ _ q161)) q172 (@Eq.refl Bool true)
   have q176 := fun (q7 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q6 _ _ _ 1 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q174) (Cash.L.refute _ _ q174) q7 rfl
   have q178 := fun (q4 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q6 _ _ _ 2 2
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q176) (Cash.L.refute _ _ q176) q4 rfl
   let q180 := Cash.Proof.pre q6 5 Cash.Proof.eps
   let q181 := Cash.Proof.leaf ⟨1, 0, 0⟩ q180
   have q182 := Cash.Proof.preB q6 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q182 rfl
   have q184 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q185 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q6) q184 (@Cash.Proof.azr ℝ q5 q10)
   have q186 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q185 (@Cash.Rules.natNonneg ℝ _ _)
   have q187 := Cash.Proof.preB q6 _ _ _ 4 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q187 rfl
   have q190 := fun (q179 : Cash.L.D q181 2) => Cash.L.Product.conflict _ _ _ q188 5 5 _ (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q183)) (Cash.L.packD _ _ q186) q179 (@Eq.refl Bool true)
   have q191 := @Cash.Proof.cLeaf ℝ q5 q180 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q192 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 q6)
   have q193 := Cash.Proof.preB q6 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q193 rfl
   have q195 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q192 q194) q183
   have q196 := Cash.Proof.powSucc _ _ _ _ _ q195 (@Cash.Proof.normAtom ℝ q5 q6) q188
   have q197 := @Cash.Proof.ajs ℝ q5 q181 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have q198 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (Eq.trans (@Cash.Rules.castNatPow ℝ _ _ _) q196) (@Cash.Proof.normOne ℝ q5) q197
   have q199 := @Cash.Proof.cLeaf ℝ q5 q180 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q200 := Cash.Proof.leaf ⟨0, 1, 0⟩ q180
   have q201 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q181 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q200 Cash.Proof.z Cash.Proof.z Cash.Proof.z q61 q199 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q202 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast q3) Cash.Proof.eps) _ _ q198 q201
   have q203 := Cash.Proof.right0 _ _ _ _ _ q61 (@Cash.Proof.azl ℝ q5 q200)
   have q204 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 1) q202 q203
   have q209 := fun (q1 : ¬1 ≤ q3) => have q205 := (@Cash.Proof.sendGap ℝ q5 ℕ (Cash.embeddingNat ℝ) q3 1 rfl (Cash.Proof.negLE _ _ _ q1) :); have q206 := (Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q204 q205) :);
     have q207 := (Cash.L.intersect _ _ 6 (Cash.L.refute _ _ q190) (@Cash.L.negD ℝ _ q200 q181 5 q191 q206) :);
     (Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ _ _ _ _ 4 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q178) (Cash.L.refute _ _ q174) q207 rfl :)
   exact Classical.byContradiction q209)

set_option maxHeartbeats 4000000 in
lemma fog_small : ((role t j r).prod (q.fog j)).size ≤ t.I.M ^ 5 := by
  change Fintype.card (Unit ⊕ (t.demand j).noise.I) ≤ _
  rw [Fintype.card_sum,Fintype.card_unit]
  change 1 + (t.demand j).noise.size ≤ _
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := SlotList.size (t.demand j).noise
   let qq3 := t.I
   let qq4 := qq3.M
   let qq5 := qq4 ^ 5
   let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let qq8 : ℝ := Nat.cast qq4
   let qq9 := Cash.Proof.pre qq8 1 Cash.Proof.eps
   let qq10 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
   let qq11 := Cash.Proof.pre (Cash.L.Lg qq10) 1 Cash.Proof.eps
   let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
   let qq13 : ℝ := Nat.cast qq2
   let qq14 := Cash.Proof.pre qq13 1 Cash.Proof.eps
   let qq15 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq14
   let qq16 := Cash.Proof.pre (Cash.L.Lg qq15) 1 Cash.Proof.eps
   let qq17 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq16
   let qq18 := Cash.Proof.node qq12 qq17
   let qq21 := Cash.Proof.pre qq8 5 Cash.Proof.eps
   let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq21
   let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 4 Cash.Proof.eps)
   let qq26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 2 Cash.Proof.eps)
   let qq29 : ℝ := Nat.cast qq3.G
   let qq30 := Cash.Proof.pre qq29 64 Cash.Proof.eps
   let qq31 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq30
   let qq33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq29 32 Cash.Proof.eps)
   let qq35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq29 16 Cash.Proof.eps)
   let qq37 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq29 8 Cash.Proof.eps)
   let qq39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq29 4 Cash.Proof.eps)
   let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq29 2 Cash.Proof.eps)
   let qq43 := Cash.Proof.pre qq29 1 Cash.Proof.eps
   let qq44 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq43
   let qq46 := qq3.L
   let qq47 := Cash.Proof.pre qq46 32 Cash.Proof.eps
   let qq48 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq47
   let qq50 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq46 16 Cash.Proof.eps)
   let qq52 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq46 8 Cash.Proof.eps)
   let qq54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq46 4 Cash.Proof.eps)
   let qq56 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq46 2 Cash.Proof.eps)
   let qq58 := Cash.Proof.pre qq46 1 Cash.Proof.eps
   let qq59 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq58
   have qq60 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have qq61 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq62 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have qq63 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq60 (@Cash.Proof.hpos ℝ qq7 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl) qq61 qq62
   have qq64 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq65 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   have qq66 := Cash.L.assemble _ _ _ _ _ _ qq63 qq63 (@Cash.Proof.hpos ℝ qq7 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨8, 0, 0⟩) rfl) qq64 qq65
   have qq67 := @Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
   have qq68 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq69 := Cash.L.assemble _ _ _ _ _ _ qq66 qq67 (@Cash.Proof.hpos ℝ qq7 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨15625, 0, 0⟩) rfl) qq68 (@Cash.Proof.aj ℝ _ _ _)
   have qq70 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have qq71 := Cash.Proof.left0 _ _ _ _ _ qq70 (@Cash.Proof.azl ℝ qq7 qq59)
   have qq72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq73 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 0⟩) rfl)
   have qq74 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq7 (⟨1000000, 0, 0⟩) rfl) qq72 qq73
   have qq75 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
   have qq76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq7 1000000) qq75
   have qq77 := @Cash.Proof.ajs ℝ qq7 qq59 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
   have qq78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq46) qq76 qq77
   have qq79 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq78 (And.left (Dial.pay t.toDial))
   have qq80 := @Cash.Proof.cLeaf ℝ qq7 qq58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq81 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq59 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq58) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq70 qq80
     (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq82 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq7 qq58) (@Eq.refl Bool true)
   let qq84 := Cash.Proof.leaf ⟨0, 1, 999999⟩ qq58
   have qq85 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq84
   have qq86 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq82 qq83 qq85) (Cash.L.negD _ _ 5 qq81 (Cash.L.packD _ _ qq79))
   have qq87 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq88 := @Cash.Proof.cLeaf ℝ qq7 qq58 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   let qq89 := Cash.Proof.leaf ⟨1, 0, 999999⟩ qq58
   have qq90 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq84 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq89 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq87 qq88 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq58) rfl
   have qq93 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq59
   have qq94 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq89 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq59 (Cash.Proof.node (Cash.Proof.leaf
     ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq59) qq91 qq92 qq93
   have qq95 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq7 (⟨1000000, 0, 0⟩) rfl) qq94 (Cash.L.negD _ _ _ qq90 qq86)
   have qq96 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   let qq97 := Cash.Proof.pre (Cash.L.Lg qq59) 1 Cash.Proof.eps
   let qq98 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq97
   have qq99 := Cash.Proof.left1 _ _ _ _ _ qq96 (@Cash.Proof.azr ℝ qq7 qq98)
   have qq100 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq101 := Cash.Proof.both _ _ _ _ _ _ _ qq99 qq100 (@Cash.Proof.azr ℝ qq7 qq98)
   let qq102 := Cash.Proof.node (Cash.Proof.node qq98 (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq104 := fun (qq57 : Cash.L.D qq59 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq59) qq69 qq71 qq101 _ _ _ _ qq57 qq74 qq95 (@Cash.L.topD ℝ qq7 qq102) (@Eq.refl Bool true)
   have qq106 := fun (qq55 : Cash.L.D qq56 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq46 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq104)
     (Cash.L.refute _ _ qq104) qq55 rfl
   have qq108 := fun (qq53 : Cash.L.D qq54 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq46 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq106)
     (Cash.L.refute _ _ qq106) qq53 rfl
   have qq110 := fun (qq51 : Cash.L.D qq52 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq46 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq108)
     (Cash.L.refute _ _ qq108) qq51 rfl
   have qq112 := fun (qq49 : Cash.L.D qq50 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq46 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq110)
     (Cash.L.refute _ _ qq110) qq49 rfl
   have qq114 := fun (qq45 : Cash.L.D qq48 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq47 _ _ _ (@Cash.Proof.preB ℝ _ qq46 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq112)
     (Cash.L.refute _ _ qq112) qq45 rfl
   have qq115 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq46)
   have qq116 := Cash.Proof.preB qq46 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq116 rfl
   have qq118 := Cash.Proof.preB qq46 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq118 rfl
   have qq120 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq115 qq117) qq119
   have qq121 := Cash.Proof.preB qq46 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq121 rfl
   have qq123 := Cash.Proof.preB qq46 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq123 rfl
   have qq125 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq120 qq122) qq124
   have qq126 := Cash.Proof.preB qq46 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq126 rfl
   have qq128 := @Cash.Proof.cLeaf ℝ qq7 qq47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq129 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq47
   have qq130 := @Cash.Proof.normNeg ℝ _ (qq46 ^ 32) qq48 qq129 (Cash.Proof.powDouble _ _ _ _ qq125 qq127) qq128
   have qq131 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq29) qq130 (@Cash.Proof.ajs ℝ qq7 qq44 qq129)
   have qq132 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq131 (And.left (And.right (Dial.pay t.toDial)))
   have qq133 := @Cash.Proof.cLeaf ℝ qq7 qq47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq134 := @Cash.Proof.cLeaf ℝ qq7 qq43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq135 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq43
   have qq136 := @Cash.Proof.both ℝ _ qq129 qq44 qq48 qq135 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq133 qq134 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq137 := @Cash.Proof.cLeaf ℝ qq7 qq43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq138 := @Cash.Proof.both ℝ _ qq48 qq135 qq129 qq44 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq128 qq137 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq139 := Cash.L.negD _ _ 6 qq138 (Cash.L.negD _ _ 5 qq136 (Cash.L.packD _ _ qq132))
   have qq140 := Cash.Proof.left0 _ _ _ _ _ qq133 (@Cash.Proof.azl ℝ qq7 qq44)
   let qq141 := Cash.Proof.pre (Cash.L.Lg qq48) 1 Cash.Proof.eps
   have qq142 := @Cash.Proof.cLeaf ℝ qq7 qq141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq143 := Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps
   let qq144 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq143
   have qq145 := Cash.Proof.left1 _ _ _ _ _ qq142 (@Cash.Proof.azr ℝ qq7 qq144)
   let qq146 := Cash.Proof.node qq144 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq141)
   have qq148 := fun (qq42 : Cash.L.D qq44 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq44) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq48) qq140 qq145 _ _ 5 _ qq42
     (Cash.L.refute _ _ qq114) qq139 (@Cash.L.topD ℝ qq7 qq146) (@Eq.refl Bool true)
   have qq150 := fun (qq40 : Cash.L.D qq41 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq29 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq148)
     (Cash.L.refute _ _ qq148) qq40 rfl
   have qq152 := fun (qq38 : Cash.L.D qq39 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq29 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq150)
     (Cash.L.refute _ _ qq150) qq38 rfl
   have qq154 := fun (qq36 : Cash.L.D qq37 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq29 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq152)
     (Cash.L.refute _ _ qq152) qq36 rfl
   have qq156 := fun (qq34 : Cash.L.D qq35 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq29 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq154)
     (Cash.L.refute _ _ qq154) qq34 rfl
   have qq158 := fun (qq32 : Cash.L.D qq33 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq29 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq156)
     (Cash.L.refute _ _ qq156) qq32 rfl
   have qq160 := fun (qq28 : Cash.L.D qq31 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq30 _ _ _ (@Cash.Proof.preB ℝ _ qq29 _ _ _ 32 32 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq158)
     (Cash.L.refute _ _ qq158) qq28 rfl
   have qq161 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq29)
   have qq162 := Cash.Proof.preB qq29 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq162 rfl
   have qq164 := Cash.Proof.preB qq29 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq164 rfl
   have qq166 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq161 qq163) qq165
   have qq167 := Cash.Proof.preB qq29 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq167 rfl
   have qq169 := Cash.Proof.preB qq29 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq169 rfl
   have qq171 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq166 qq168) qq170
   have qq172 := Cash.Proof.preB qq29 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq173 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq172 rfl
   have qq174 := Cash.Proof.preB qq29 _ _ _ 32 32 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq174 rfl
   have qq176 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq171 qq173) qq175
   have qq177 := @Cash.Proof.cLeaf ℝ qq7 qq30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq178 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq30
   have qq179 := @Cash.Proof.normNeg ℝ _ (qq29 ^ 64) qq31 qq178 qq176 qq177
   have qq180 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq8) qq179 (@Cash.Proof.ajs ℝ qq7 qq10 qq178)
   have qq181 := And.left (And.right (And.right (Dial.pay t.toDial)))
   have qq182 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq180 qq181
   have qq183 := @Cash.Proof.cLeaf ℝ qq7 qq30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq184 := @Cash.Proof.cLeaf ℝ qq7 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq185 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
   have qq186 := @Cash.Proof.both ℝ _ qq178 qq10 qq31 qq185 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq183 qq184 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq187 := @Cash.Proof.cLeaf ℝ qq7 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq188 := @Cash.Proof.left1 ℝ _ qq31 qq185 qq10 Cash.Proof.z qq31 qq187 (@Cash.Proof.azr ℝ qq7 qq31)
   have qq189 := @Cash.Proof.cLeaf ℝ qq7 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq190 := Cash.Proof.pre (Cash.L.Lg qq31) 1 Cash.Proof.eps
   let qq191 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq190
   have qq192 := Cash.Proof.left0 _ _ _ _ _ qq189 (@Cash.Proof.azl ℝ qq7 qq191)
   have qq193 := @Cash.Proof.cLeaf ℝ qq7 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq194 := @Cash.Proof.cLeaf ℝ qq7 qq190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq195 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq190
   let qq196 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq11
   have qq197 := @Cash.Proof.both ℝ _ qq12 qq195 qq196 qq191 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq193 qq194 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   let qq198 := Cash.Proof.node qq12 qq195
   have qq199 := Cash.L.negD _ _ _ qq197 (@Cash.L.topD ℝ qq7 qq198)
   have qq201 := fun (qq27 : Cash.L.D qq10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq31) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq10) qq188 qq192 _ _ 6 7 (Cash.L.refute _ _ qq160) qq27
     (Cash.L.negD _ _ 5 qq186 (Cash.L.packD _ _ qq182)) qq199 (@Eq.refl Bool true)
   have qq203 := fun (qq25 : Cash.L.D qq26 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ qq9 qq9 _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq201)
     (Cash.L.refute _ _ qq201) qq25 rfl
   have qq205 := fun (qq23 : Cash.L.D qq24 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq203)
     (Cash.L.refute _ _ qq203) qq23 rfl
   have qq207 := fun (qq20 : Cash.L.D qq22 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ qq9 qq21 _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 4 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq205)
     (Cash.L.refute _ _ qq201) qq20 rfl
   have qq208 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq7 qq8)
   have qq209 := Cash.Proof.preB qq8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq209 rfl
   have qq211 := Cash.Proof.preB qq8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq211 rfl
   have qq213 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq208 qq210) qq212
   have qq214 := Cash.Proof.preB qq8 _ _ _ 4 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq214 rfl
   have qq216 := Cash.Proof.powSucc _ _ _ _ _ qq213 (@Cash.Proof.normAtom ℝ qq7 qq8) qq215
   have qq217 := Eq.trans (@Cash.Rules.castNatPow ℝ qq7 qq4 5) qq216
   have qq218 := @Cash.Proof.ajs ℝ qq7 qq22 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have qq219 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ qq217 (@Cash.Proof.normOne ℝ qq7) qq218
   have qq220 := @Cash.Proof.cLeaf ℝ qq7 qq21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq221 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq21
   have qq222 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq22 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq221 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq87 qq220 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq223 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast qq5) Cash.Proof.eps) _ _ qq219 qq222
   have qq224 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ _ qq2) (@Cash.Proof.normAdd ℝ _ _ qq13 _ qq15 _ (@Cash.Proof.normNat ℝ _ 1) (@Cash.Proof.normAtom ℝ _ qq13) (@Cash.Proof.aj ℝ _ _ qq15))) qq223
     (@Cash.Proof.right0 ℝ _ _ qq221 _ qq15 _ (@Cash.Proof.left0 ℝ _ _ qq15 _ _ qq15 qq87 (@Cash.Proof.azl ℝ _ qq15)) (@Cash.Proof.aj ℝ _ qq15 qq221))
   have qq226 := @Cash.Proof.cLeaf ℝ qq7 qq21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq227 := @Cash.Proof.left1 ℝ _ qq15 qq221 qq22 Cash.Proof.z qq15 qq226 (@Cash.Proof.azr ℝ qq7 qq15)
   let qq228 := Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps
   have qq229 := @Cash.Proof.cLeaf ℝ qq7 qq228 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq230 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq16
   have qq231 := Cash.Proof.left0 _ _ _ _ _ qq229 (@Cash.Proof.azl ℝ qq7 qq230)
   have qq232 := @Cash.Proof.cLeaf ℝ qq7 qq228 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq233 := @Cash.Proof.cLeaf ℝ qq7 qq16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq234 := Cash.Proof.both _ _ _ _ _ _ _ qq232 qq233 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   let qq235 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq228
   let qq236 := Cash.Proof.node qq235 qq17
   have qq237 := Cash.L.negD _ _ _ qq234 (@Cash.L.topD ℝ qq7 qq236)
   have qq240 := @Demand.noise_le t.toStage t.U t.roll (t.demand j)
   have qq241 := @Cash.Proof.sendCmp ℝ qq7 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge qq2 qq4 qq240
   have qq242 := @Cash.Proof.cLeaf ℝ qq7 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq243 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq14
   have qq244 := @Cash.Proof.normNeg ℝ _ qq13 qq15 qq243 (@Cash.Proof.normAtom ℝ qq7 qq13) qq242
   have qq245 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq8) qq244 (@Cash.Proof.ajs ℝ qq7 qq10 qq243)
   have qq246 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ qq245 qq241)
   have qq247 := @Cash.Proof.cLeaf ℝ qq7 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq248 := @Cash.Proof.both ℝ _ qq243 qq10 qq15 qq185 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq247 qq184 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq252 := @Cash.Proof.hpos ℝ qq7 (⟨100000000, 0, 69314718⟩) rfl
   have qq253 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq254 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have qq255 := Cash.L.log2Upper _ _ qq60 (Cash.Proof.left1 _ _ _ _ _ qq253 qq254)
   have qq256 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq257 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq258 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq257 rfl
   have qq259 := Cash.Proof.mulL _ _ _ _ _ _ qq256 qq258 (@Cash.Proof.aj ℝ _ _ _)
   have qq260 := Cash.L.posScaleD _ _ _ 1 qq252 qq259 (Cash.L.packD _ _ qq255)
   have qq261 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq260
   have qq262 := @Cash.Proof.hpos ℝ qq7 (⟨54720600959517758212992, 0, 6975390624⟩) rfl
   have qq263 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨54720600959517758212992, 0, 6975390624⟩) (⟨54720600959517758212992, 0, 6975390624⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq264 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨54720600959517758212992, 0, 6975390624⟩) (⟨0, 202099554722807808, 17856⟩) qq257 rfl
   have qq265 := Cash.Proof.mulL _ _ _ _ _ _ qq263 qq264 (@Cash.Proof.aj ℝ _ _ _)
   have qq266 := @Cash.Proof.aLeaf ℝ qq7 qq11 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq267 := @Cash.Proof.cLeaf ℝ qq7 qq11 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq268 := Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps
   let qq269 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq268
   have qq270 := Cash.Proof.left1 _ _ _ _ _ qq267 (@Cash.Proof.azr ℝ qq7 qq269)
   have qq271 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq10) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq26) qq210 qq266 qq270
   have qq272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq268) (@Eq.refl Bool true)
   have qq273 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq11) (@Eq.refl Bool true)
   let qq274 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq268
   let qq275 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq11
   have qq276 := Cash.Proof.mulL _ _ _ _ _ _ qq272 qq273 (@Cash.Proof.aj ℝ qq7 qq274 qq275)
   have qq277 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq271)) qq276
   have qq280 := fun (qq278 : Cash.L.D qq146 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq44) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq48) qq140 qq145 _ _ 5 _ (@Cash.L.topD ℝ qq7 qq44)
     (Cash.L.refute _ _ qq114) qq139 qq278 rfl
   have qq281 := @Cash.L.unpackD ℝ qq7 qq146 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq280)
   have qq282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq143) (@Eq.refl Bool true)
   have qq283 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq141) rfl
   let qq284 := Cash.Proof.leaf ⟨256, 0, 0⟩ qq143
   let qq285 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq141
   have qq286 := Cash.Proof.mulL _ _ _ _ _ _ qq282 qq283 (@Cash.Proof.aj ℝ qq7 qq284 qq285)
   have qq287 := Cash.Proof.hmul _ _ _ _ _ qq281 (@Cash.Proof.hpos ℝ qq7 (⟨256, 0, 0⟩) rfl) qq286
   have qq288 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq277 qq287 (@Cash.Proof.both ℝ _ qq274 qq275 qq284 qq285 _ _ _ (@Cash.Proof.aj ℝ _ qq274 qq284) (@Cash.Proof.ajs ℝ _ qq275 qq285) (@Cash.Proof.aj ℝ _ _ _))
   have qq291 := fun (qq289 : Cash.L.D qq102 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq59) qq69 qq71 qq101 _ _ _ _ (@Cash.L.topD ℝ qq7 qq59) qq74 qq95 qq289 rfl
   have qq292 := @Cash.L.unpackD ℝ qq7 qq102 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq291)
   have qq293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8192, 0, 0⟩) (⟨8192, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq97) (@Eq.refl Bool true)
   have qq294 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨8192, 0, 0⟩) (⟨0, 49152, 0⟩) qq257 rfl
   let qq295 := Cash.Proof.leaf ⟨8192, 0, 0⟩ qq97
   have qq296 := @Cash.Proof.aj ℝ qq7 qq295 (Cash.Proof.leaf ⟨0, 49152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq297 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq298 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8192, 0, 0⟩) (⟨0, 8192, 0⟩) qq297 (@Eq.refl Bool true)
   have qq299 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq295 (Cash.Proof.leaf ⟨0, 49152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq300 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq293 qq294 qq296) qq298 qq299
   have qq301 := Cash.Proof.hmul _ _ _ _ _ qq292 (@Cash.Proof.hpos ℝ qq7 (⟨8192, 0, 0⟩) rfl) qq300
   let qq302 := Cash.Proof.node qq274 qq284
   have qq303 := @Cash.Proof.aj ℝ qq7 qq275 (Cash.Proof.leaf ⟨0, 49152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let qq304 := Cash.Proof.node qq275 (Cash.Proof.leaf ⟨0, 49152, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq305 := Cash.Proof.left1 _ _ _ _ _ qq303 (@Cash.Proof.aj ℝ qq7 qq285 qq304)
   let qq306 := Cash.Proof.node qq302 qq295
   let qq307 := Cash.Proof.node qq285 qq304
   have qq308 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq302 qq295) qq305 (@Cash.Proof.aj ℝ qq7 qq306 qq307)
   have qq309 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq306 qq307) (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq310 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq288 qq301 (Cash.Proof.right0 _ _ _ _ _ qq308 qq309)
   have qq311 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨54720600959517758212992, 0, 6975390624⟩ Cash.Proof.eps) qq306
   have qq312 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 202099554722807808, 17856⟩) (⟨0, 49152, 0⟩) (⟨0, 202099555600515072, 17856⟩) rfl
   have qq313 := @Cash.Proof.aj ℝ qq7 qq275 (Cash.Proof.leaf ⟨0, 202099555600515072, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let qq314 := Cash.Proof.node qq275 (Cash.Proof.leaf ⟨0, 202099555600515072, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq315 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq312 qq313) (@Cash.Proof.aj ℝ qq7 qq285 qq314)
   let qq316 := Cash.Proof.node (Cash.Proof.leaf ⟨54720600959517758212992, 0, 6975390624⟩ Cash.Proof.eps) qq306
   let qq317 := Cash.Proof.node qq285 qq314
   have qq318 := Cash.Proof.both _ _ _ _ _ _ _ qq311 qq315 (@Cash.Proof.aj ℝ qq7 qq316 qq317)
   have qq319 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq316 qq317) (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq320 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq261 qq262 qq265) qq310 (Cash.Proof.right0 _ _ _ _ _ qq318 qq319)
   let qq321 := Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps
   have qq322 := @Cash.Proof.aLeaf ℝ qq7 qq321 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq323 := @Cash.Proof.cLeaf ℝ qq7 qq321 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq324 := Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps
   let qq325 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq324
   have qq326 := Cash.Proof.left1 _ _ _ _ _ qq323 (@Cash.Proof.azr ℝ qq7 qq325)
   have qq327 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq39) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq37) qq168 qq322 qq326
   have qq328 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq324) (@Eq.refl Bool true)
   have qq329 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq321) (@Eq.refl Bool true)
   let qq330 := Cash.Proof.leaf ⟨32, 0, 0⟩ qq324
   let qq331 := Cash.Proof.leaf ⟨0, 64, 0⟩ qq321
   have qq332 := Cash.Proof.mulL _ _ _ _ _ _ qq328 qq329 (@Cash.Proof.aj ℝ qq7 qq330 qq331)
   have qq333 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq327)) qq332
   have qq334 := @Cash.Proof.aLeaf ℝ qq7 qq143 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq335 := @Cash.Proof.cLeaf ℝ qq7 qq143 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq336 := Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps
   let qq337 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq336
   have qq338 := Cash.Proof.left0 _ _ _ _ _ qq335 (@Cash.Proof.azl ℝ qq7 qq337)
   have qq339 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq44) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq41) qq163 qq334 qq338
   have qq340 := @Cash.Proof.cLeaf ℝ qq7 qq336 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq341 := Cash.Proof.both _ _ _ _ _ _ _ qq335 qq340 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq342 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq143) rfl
   have qq343 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq336) rfl
   let qq344 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq336
   have qq345 := Cash.Proof.mulL _ _ _ _ _ _ qq342 qq343 (@Cash.Proof.aj ℝ qq7 qq144 qq344)
   have qq346 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq345 (Cash.L.negD _ _ 4 qq341 (Cash.L.packD _ _ qq339))
   have qq347 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq144 qq344) Cash.Proof.Kind.eq qq346
   have qq348 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq143) rfl
   have qq349 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq336) rfl
   let qq350 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq143
   let qq351 := Cash.Proof.leaf ⟨128, 0, 0⟩ qq336
   have qq352 := Cash.Proof.mulL _ _ _ _ _ _ qq348 qq349 (@Cash.Proof.aj ℝ qq7 qq350 qq351)
   let qq353 := Cash.Proof.pre (Cash.L.Lg qq52) 1 Cash.Proof.eps
   have qq354 := @Cash.Proof.aLeaf ℝ qq7 qq353 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq355 := @Cash.Proof.cLeaf ℝ qq7 qq353 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq356 := Cash.Proof.pre (Cash.L.Lg qq50) 1 Cash.Proof.eps
   let qq357 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq356
   have qq358 := Cash.Proof.left1 _ _ _ _ _ qq355 (@Cash.Proof.azr ℝ qq7 qq357)
   have qq359 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq52) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq50) qq124 qq354 qq358
   have qq360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq356) (@Eq.refl Bool true)
   have qq361 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq353) (@Eq.refl Bool true)
   let qq362 := Cash.Proof.leaf ⟨512, 0, 0⟩ qq356
   let qq363 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq353
   have qq364 := Cash.Proof.mulL _ _ _ _ _ _ qq360 qq361 (@Cash.Proof.aj ℝ qq7 qq362 qq363)
   have qq365 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq359)) qq364
   have qq366 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq347 qq352) qq365 (@Cash.Proof.right0 ℝ _ qq362 qq363 _ _ _ (@Cash.Proof.left1 ℝ _ qq350 qq351 qq362 _ _ (@Cash.Proof.aj ℝ _ qq351 qq362) (@Cash.Proof.aj ℝ _ qq350 _))
     (@Cash.Proof.aj ℝ _ _ qq363))
   have qq367 := @Cash.Proof.aLeaf ℝ qq7 qq97 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq368 := @Cash.Proof.cLeaf ℝ qq7 qq97 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq369 := Cash.Proof.pre (Cash.L.Lg qq56) 1 Cash.Proof.eps
   let qq370 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq369
   have qq371 := Cash.Proof.left0 _ _ _ _ _ qq368 (@Cash.Proof.azl ℝ qq7 qq370)
   have qq372 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq59) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq56) qq117 qq367 qq371
   have qq373 := @Cash.Proof.cLeaf ℝ qq7 qq369 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq374 := Cash.Proof.both _ _ _ _ _ _ _ qq368 qq373 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq375 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq97) rfl
   have qq376 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq369) rfl
   let qq377 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq369
   have qq378 := Cash.Proof.mulL _ _ _ _ _ _ qq375 qq376 (@Cash.Proof.aj ℝ qq7 qq98 qq377)
   have qq379 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq378 (Cash.L.negD _ _ 4 qq374 (Cash.L.packD _ _ qq372))
   have qq380 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq98 qq377) Cash.Proof.Kind.eq qq379
   have qq381 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq97) rfl
   have qq382 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq369) rfl
   let qq383 := Cash.Proof.leaf ⟨0, 8192, 0⟩ qq97
   let qq384 := Cash.Proof.leaf ⟨4096, 0, 0⟩ qq369
   have qq385 := Cash.Proof.mulL _ _ _ _ _ _ qq381 qq382 (@Cash.Proof.aj ℝ qq7 qq383 qq384)
   have qq386 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq366 (Cash.Proof.heqMul _ _ _ qq380 qq385) (@Cash.Proof.left0 ℝ _ _ qq363 _ _ _ (@Cash.Proof.both ℝ _ qq350 _ qq383 qq384 _ _ _ (@Cash.Proof.aj ℝ _ qq350 qq383)
     (@Cash.Proof.aj ℝ _ _ qq384) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq363))
   have qq387 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq333 qq386 (@Cash.Proof.both ℝ _ qq330 qq331 _ qq363 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ qq330 _ _ (@Cash.Proof.aj ℝ _ qq330 _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.ajs ℝ _ qq331 qq363) (@Cash.Proof.aj ℝ _ _ _))
   let qq388 := Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps
   have qq389 := @Cash.Proof.aLeaf ℝ qq7 qq388 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq390 := @Cash.Proof.cLeaf ℝ qq7 qq388 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq391 := Cash.Proof.pre (Cash.L.Lg qq33) 1 Cash.Proof.eps
   let qq392 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq391
   have qq393 := Cash.Proof.left1 _ _ _ _ _ qq390 (@Cash.Proof.azr ℝ qq7 qq392)
   have qq394 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq35) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq33) qq173 qq389 qq393
   have qq395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq391) (@Eq.refl Bool true)
   have qq396 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq388) (@Eq.refl Bool true)
   let qq397 := Cash.Proof.leaf ⟨8, 0, 0⟩ qq391
   let qq398 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq388
   have qq399 := Cash.Proof.mulL _ _ _ _ _ _ qq395 qq396 (@Cash.Proof.aj ℝ qq7 qq397 qq398)
   have qq400 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq394)) qq399
   have qq401 := @Cash.Proof.aLeaf ℝ qq7 qq356 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq402 := @Cash.Proof.cLeaf ℝ qq7 qq356 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq403 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq141)
   have qq404 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq50) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq48) qq127 qq401 (Cash.Proof.left0 _ _ _ _ _ qq402 qq403)
   have qq405 := @Cash.Proof.cLeaf ℝ qq7 qq141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq406 := Cash.Proof.both _ _ _ _ _ _ _ qq402 qq405 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq407 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq356) rfl
   have qq408 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq141) rfl
   let qq409 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq141
   have qq410 := Cash.Proof.mulL _ _ _ _ _ _ qq407 qq408 (@Cash.Proof.aj ℝ qq7 qq357 qq409)
   have qq411 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq410 (Cash.L.negD _ _ 4 qq406 (Cash.L.packD _ _ qq404))
   have qq412 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq357 qq409) Cash.Proof.Kind.eq qq411
   have qq413 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq356) rfl
   have qq414 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq141) rfl
   let qq415 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq356
   let qq416 := Cash.Proof.leaf ⟨256, 0, 0⟩ qq141
   have qq417 := Cash.Proof.mulL _ _ _ _ _ _ qq413 qq414 (@Cash.Proof.aj ℝ qq7 qq415 qq416)
   have qq418 := @Cash.Proof.aLeaf ℝ qq7 qq268 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq419 := @Cash.Proof.cLeaf ℝ qq7 qq268 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq420 := Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps
   let qq421 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq420
   have qq422 := Cash.Proof.left0 _ _ _ _ _ qq419 (@Cash.Proof.azl ℝ qq7 qq421)
   have qq423 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq26) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq24) qq212 qq418 qq422
   have qq424 := @Cash.Proof.cLeaf ℝ qq7 qq420 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq425 := Cash.Proof.both _ _ _ _ _ _ _ qq419 qq424 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq426 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq268) rfl
   have qq427 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq420) rfl
   let qq428 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq420
   have qq429 := Cash.Proof.mulL _ _ _ _ _ _ qq426 qq427 (@Cash.Proof.aj ℝ qq7 qq269 qq428)
   have qq430 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq429 (Cash.L.negD _ _ 4 qq425 (Cash.L.packD _ _ qq423))
   have qq431 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq269 qq428) Cash.Proof.Kind.eq qq430
   have qq432 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq268) rfl
   have qq433 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq420) rfl
   let qq434 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq268
   have qq435 := Cash.Proof.mulL _ _ _ _ _ _ qq432 qq433 (@Cash.Proof.aj ℝ qq7 qq434 qq421)
   have qq436 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq412 qq417) (Cash.Proof.heqMul _ _ _ qq431 qq435) (@Cash.Proof.right1 ℝ _ qq434 qq421 _ _ _ (@Cash.Proof.left1 ℝ _ qq415 qq416 qq421 _ _ (@Cash.Proof.aj ℝ _ qq416 qq421)
     (@Cash.Proof.aj ℝ _ qq415 _)) (@Cash.Proof.aj ℝ _ qq434 _))
   let qq437 := Cash.Proof.node qq416 qq421
   let qq438 := Cash.Proof.node qq397 qq437
   have qq439 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq397 qq437) (@Cash.Proof.aj ℝ qq7 qq415 qq438)
   let qq440 := Cash.Proof.node qq415 qq438
   have qq441 := Cash.Proof.right1 _ _ _ _ _ qq439 (@Cash.Proof.aj ℝ qq7 qq434 qq440)
   have qq442 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq434 qq440) qq398
   have qq443 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq400 qq436 (Cash.Proof.left0 _ _ _ _ _ qq441 qq442)
   have qq446 := fun (qq444 : Cash.L.D qq198 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq31) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq10) qq188 qq192 _ _ 6 1 (Cash.L.refute _ _ qq160)
     (@Cash.L.topD ℝ qq7 qq10) (Cash.L.negD _ _ 5 qq186 (Cash.L.packD _ _ qq182)) (@Cash.L.negD ℝ _ qq198 _ 2 qq197 qq444) rfl
   have qq447 := @Cash.L.unpackD ℝ qq7 qq198 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq446)
   have qq448 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq11) rfl
   have qq449 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq190) rfl
   let qq450 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq11
   let qq451 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq190
   have qq452 := Cash.Proof.mulL _ _ _ _ _ _ qq448 qq449 (@Cash.Proof.aj ℝ qq7 qq450 qq451)
   have qq453 := Cash.Proof.hmul _ _ _ _ _ qq447 (@Cash.Proof.hpos ℝ qq7 (⟨4, 0, 0⟩) rfl) qq452
   have qq454 := @Cash.Proof.hpos ℝ qq7 (⟨50000000, 0, 34657358⟩) rfl
   have qq455 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have qq456 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq457 := Cash.L.log2Lower _ _ qq60 (Cash.Proof.left0 _ _ _ _ _ qq455 qq456)
   have qq458 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq459 := Cash.Proof.both _ _ _ _ _ _ _ qq455 qq458 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq460 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq461 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq257 rfl
   have qq462 := Cash.Proof.mulL _ _ _ _ _ _ qq460 qq461 (@Cash.Proof.aj ℝ _ _ _)
   have qq463 := Cash.L.posScaleD _ _ _ 2 qq454 qq462 (Cash.L.negD _ _ 1 qq459 (Cash.L.packD _ _ qq457))
   have qq464 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have qq465 := Cash.Proof.both _ _ _ _ _ _ _ qq87 qq464 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq466 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq465 qq463)
   have qq467 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨54720600959517758212992, 0, 6975390624⟩) (⟨0, 54720600959517758212992, 6975390624⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
   have qq468 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨54720600959517758212992, 0, 6975390624⟩) (⟨202099557638488064, 0, 17856⟩) qq257 rfl
   have qq469 := Cash.Proof.mulL _ _ _ _ _ _ qq467 qq468 (@Cash.Proof.aj ℝ _ _ _)
   have qq470 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq453 (Cash.Proof.hmul _ _ _ _ _ qq466 qq262 qq469) (@Cash.Proof.left0 ℝ _ qq450 qq451 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ qq450 _ _ (@Cash.Proof.aj ℝ _ qq450 _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq451))
   have qq471 := @Cash.Proof.ajs ℝ qq7 qq434 (Cash.Proof.leaf ⟨0, 54720600959517758212992, 6975390624⟩ Cash.Proof.eps)
   let qq472 := Cash.Proof.node qq450 (Cash.Proof.leaf ⟨202099557638488064, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let qq473 := Cash.Proof.node qq438 qq472
   have qq474 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq7 qq438 qq472) (@Cash.Proof.aj ℝ qq7 qq415 qq473)
   let qq475 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 54720600959517758212992, 6975390624⟩ Cash.Proof.eps) qq434
   let qq476 := Cash.Proof.node qq415 qq473
   have qq477 := Cash.Proof.both _ _ _ _ _ _ _ qq471 qq474 (@Cash.Proof.aj ℝ qq7 qq475 qq476)
   have qq478 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq475 qq476) (Cash.Proof.node qq398 qq451)
   have qq479 := Cash.Proof.both _ _ _ _ _ _ _ qq477 (@Cash.Proof.aj ℝ qq7 qq398 qq451) qq478
   have qq480 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq443 qq470 qq479
   have qq481 := @Cash.Proof.cLeaf ℝ qq7 qq356 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
   have qq482 := @Cash.Proof.left1 ℝ _ qq351 qq362 qq415 Cash.Proof.z qq351 qq481 (@Cash.Proof.azr ℝ qq7 qq351)
   let qq483 := Cash.Proof.node qq351 qq384
   have qq484 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node qq351 qq362) qq384 qq415 qq351 qq483 qq482 (@Cash.Proof.aj ℝ qq7 qq351 qq384)
   have qq485 := Cash.Proof.left1 _ _ _ _ _ qq484 (@Cash.Proof.aj ℝ qq7 qq330 qq483)
   let qq486 := Cash.Proof.node qq330 qq483
   have qq487 := Cash.Proof.right0 _ _ _ _ _ qq485 (@Cash.Proof.aj ℝ qq7 qq486 qq473)
   let qq488 := Cash.Proof.node qq434 qq350
   have qq489 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq350 qq434) (@Cash.Proof.aj ℝ qq7 qq488 qq383)
   let qq490 := Cash.Proof.node qq488 qq383
   have qq491 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 54720600959517758212992, 6975390624⟩ Cash.Proof.eps) qq490
   let qq492 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 54720600959517758212992, 6975390624⟩ Cash.Proof.eps) qq490
   let qq493 := Cash.Proof.node qq486 qq473
   have qq494 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq489 qq491) qq487 (@Cash.Proof.aj ℝ qq7 qq492 qq493)
   let qq495 := Cash.Proof.node qq398 qq363
   let qq496 := Cash.Proof.node qq451 qq331
   have qq497 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq363 qq398) (@Cash.Proof.ajs ℝ qq7 qq331 qq451) (@Cash.Proof.aj ℝ qq7 qq495 qq496)
   have qq498 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq492 qq493) (Cash.Proof.node qq495 qq496)
   have qq499 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq387 qq480 (Cash.Proof.both _ _ _ _ _ _ _ qq494 qq497 qq498)
   have qq500 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨54720600959517758212992, 0, 6975390624⟩) (⟨0, 54720600959517758212992, 6975390624⟩) rfl
   have qq501 := @Cash.Proof.cLeaf ℝ qq7 qq268 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq502 := @Cash.Proof.cLeaf ℝ qq7 qq143 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
   have qq503 := @Cash.Proof.both ℝ _ qq274 qq284 qq434 qq350 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq501 qq502 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq504 := @Cash.Proof.cLeaf ℝ qq7 qq97 (⟨8192, 0, 0⟩) (⟨0, 8192, 0⟩) rfl
   have qq505 := @Cash.Proof.both ℝ _ qq302 qq295 qq488 qq383 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq503 qq504 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq506 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨54720600959517758212992, 0, 6975390624⟩ Cash.Proof.eps) qq306 (Cash.Proof.leaf
     ⟨0, 54720600959517758212992, 6975390624⟩ Cash.Proof.eps) qq490 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq500 qq505 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq507 := @Cash.Proof.cLeaf ℝ qq7 qq141 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   have qq508 := Cash.Proof.right0 _ _ _ _ _ qq507 (@Cash.Proof.azl ℝ qq7 qq421)
   let qq509 := Cash.Proof.node qq397 qq421
   have qq510 := @Cash.Proof.right1 ℝ _ qq397 qq437 qq285 qq421 qq509 qq508 (@Cash.Proof.aj ℝ qq7 qq397 qq421)
   have qq511 := @Cash.Proof.cLeaf ℝ qq7 qq11 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq512 := @Cash.Proof.aLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 202099555600515072, 17856⟩) (⟨202099557638488064, 0, 17856⟩) (⟨2037972992, 0, 17856⟩) rfl
   have qq513 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨2037972992, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq514 := @Cash.Proof.aj ℝ qq7 qq509 (Cash.Proof.leaf ⟨2037972992, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq515 := Cash.Proof.both _ _ _ _ _ _ _ qq510 (Cash.Proof.both _ _ _ _ _ _ _ qq511 qq512 qq513) qq514
   let qq516 := Cash.Proof.node qq509 (Cash.Proof.leaf ⟨2037972992, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq517 := Cash.Proof.right1 _ _ _ _ _ qq515 (@Cash.Proof.aj ℝ qq7 qq486 qq516)
   have qq518 := Cash.Proof.both _ _ _ _ _ _ _ qq506 qq517 (@Cash.Proof.azl ℝ _ _)
   have qq519 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq331
   let qq520 := Cash.Proof.node qq331 (Cash.Proof.leaf ⟨0, 8192, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq521 := Cash.Proof.right1 _ _ _ _ _ qq519 (@Cash.Proof.aj ℝ qq7 qq451 qq520)
   let qq522 := Cash.Proof.node qq451 qq520
   have qq523 := Cash.Proof.right1 _ _ _ _ _ qq521 (@Cash.Proof.aj ℝ qq7 qq495 qq522)
   have qq524 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq486 qq516) (Cash.Proof.node qq495 qq522)
   have qq525 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq320 qq499 (Cash.Proof.both _ _ _ _ _ _ _ qq518 qq523 qq524)
   have qq526 := @Cash.Proof.aLeaf ℝ qq7 qq369 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq527 := @Cash.Proof.cLeaf ℝ qq7 qq369 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq528 := Cash.Proof.pre (Cash.L.Lg qq54) 1 Cash.Proof.eps
   let qq529 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq528
   have qq530 := Cash.Proof.left0 _ _ _ _ _ qq527 (@Cash.Proof.azl ℝ qq7 qq529)
   have qq531 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq56) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq54) qq119 qq526 qq530
   have qq532 := @Cash.Proof.cLeaf ℝ qq7 qq528 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq533 := Cash.Proof.both _ _ _ _ _ _ _ qq527 qq532 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq534 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq369) rfl
   have qq535 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq528) rfl
   have qq536 := Cash.Proof.mulL _ _ _ _ _ _ qq534 qq535 (@Cash.Proof.aj ℝ _ qq370 _)
   have qq537 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq536 (Cash.L.negD _ _ 4 qq533 (Cash.L.packD _ _ qq531))
   have qq538 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq370 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq528)) Cash.Proof.Kind.eq qq537
   have qq539 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq369) rfl
   have qq540 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4096, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq528) rfl
   have qq541 := Cash.Proof.mulL _ _ _ _ _ _ qq539 qq540 (@Cash.Proof.aj ℝ _ _ _)
   have qq542 := @Cash.Proof.aLeaf ℝ qq7 qq324 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq543 := @Cash.Proof.cLeaf ℝ qq7 qq324 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq544 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq388
   have qq545 := Cash.Proof.left0 _ _ _ _ _ qq543 (@Cash.Proof.azl ℝ qq7 qq544)
   have qq546 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq37) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq35) qq170 qq542 qq545
   have qq547 := @Cash.Proof.cLeaf ℝ qq7 qq388 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq548 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq324) qq544 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq324) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq388) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq543 qq547 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq549 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq324) rfl
   have qq550 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq388) rfl
   let qq551 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq388
   have qq552 := Cash.Proof.mulL _ _ _ _ _ _ qq549 qq550 (@Cash.Proof.aj ℝ qq7 qq325 qq551)
   have qq553 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq552 (Cash.L.negD _ _ 4 qq548 (Cash.L.packD _ _ qq546))
   have qq554 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq325 qq551) Cash.Proof.Kind.eq qq553
   have qq555 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq324) rfl
   have qq556 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq388) rfl
   let qq557 := Cash.Proof.leaf ⟨0, 32, 0⟩ qq324
   let qq558 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq388
   have qq559 := Cash.Proof.mulL _ _ _ _ _ _ qq555 qq556 (@Cash.Proof.aj ℝ qq7 qq557 qq558)
   have qq560 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq538 qq541) (Cash.Proof.heqMul _ _ _ qq554 qq559) (@Cash.Proof.both ℝ _ _ _ qq557 qq558 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq557) (@Cash.Proof.aj ℝ _ _ qq558)
     (@Cash.Proof.aj ℝ _ _ _))
   have qq561 := @Cash.Proof.aLeaf ℝ qq7 qq528 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq562 := @Cash.Proof.cLeaf ℝ qq7 qq528 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq563 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq353
   have qq564 := Cash.Proof.left0 _ _ _ _ _ qq562 (@Cash.Proof.azl ℝ qq7 qq563)
   have qq565 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq54) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq52) qq122 qq561 qq564
   have qq566 := @Cash.Proof.cLeaf ℝ qq7 qq353 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq567 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq528) qq563 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq528) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq353) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq562 qq566 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq568 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq528) rfl
   have qq569 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq353) rfl
   let qq570 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq353
   have qq571 := Cash.Proof.mulL _ _ _ _ _ _ qq568 qq569 (@Cash.Proof.aj ℝ qq7 qq529 qq570)
   have qq572 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq571 (Cash.L.negD _ _ 4 qq567 (Cash.L.packD _ _ qq565))
   have qq573 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq529 qq570) Cash.Proof.Kind.eq qq572
   have qq574 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq528) rfl
   have qq575 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq353) rfl
   let qq576 := Cash.Proof.leaf ⟨0, 2048, 0⟩ qq528
   let qq577 := Cash.Proof.leaf ⟨1024, 0, 0⟩ qq353
   have qq578 := Cash.Proof.mulL _ _ _ _ _ _ qq574 qq575 (@Cash.Proof.aj ℝ qq7 qq576 qq577)
   have qq579 := @Cash.Proof.cLeaf ℝ qq7 qq528 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
   have qq580 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq528) qq558 qq576 Cash.Proof.z qq558 qq579 (@Cash.Proof.azl ℝ qq7 qq558)
   have qq581 := Cash.Proof.right0 _ _ _ _ _ qq580 (@Cash.Proof.aj ℝ qq7 qq558 qq577)
   let qq582 := Cash.Proof.leaf ⟨0, 4096, 0⟩ qq369
   let qq583 := Cash.Proof.node qq558 qq577
   have qq584 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq557 qq582) qq583
   have qq585 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq560 (Cash.Proof.heqMul _ _ _ qq573 qq578) (Cash.Proof.left1 _ _ _ _ _ qq581 qq584)
   let qq587 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq228
   let qq588 := Cash.Proof.node (Cash.Proof.node qq421 qq12) qq587
   have qq589 := @Cash.Proof.cLeaf ℝ qq7 qq420 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq590 := Cash.Proof.both _ _ _ _ _ _ _ qq589 qq189 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq591 := Cash.Proof.left0 _ _ _ _ _ qq590 (@Cash.Proof.azl ℝ qq7 qq235)
   have qq592 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq24) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq10) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq22) qq215
     (@Cash.Proof.aj ℝ qq7 qq421 qq12) qq591
   have qq593 := @Cash.L.weaken ℝ _ qq22 1 3 rfl (Cash.L.refute _ _ qq207)
   have qq595 := fun (qq586 : Cash.L.D qq588 3) => Cash.L.orClash _ _ _ _ qq592 qq593 (@Cash.L.negD ℝ _ qq588 _ 3 (@Cash.Proof.both ℝ _ _ qq587 _ qq235 _ _ _ (@Cash.Proof.both ℝ _ qq421 qq12 _ qq196 _ _ _ qq424 qq193
     (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) qq229 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) qq586)
   have qq596 := @Cash.L.unpackD ℝ qq7 qq588 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq595)
   have qq597 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq228) rfl
   have qq598 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq420) rfl
   have qq599 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq11) rfl
   let qq600 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq420
   have qq601 := Cash.Proof.mulL _ _ _ _ _ _ qq598 qq599 (@Cash.Proof.aj ℝ qq7 qq600 qq196)
   have qq602 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq600 qq196) qq235
   have qq603 := Cash.Proof.heqMul _ _ _ qq596 (Cash.Proof.mulL _ _ _ _ _ _ qq601 qq597 qq602)
   have qq604 := @Cash.Proof.aLeaf ℝ qq7 qq391 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq605 := @Cash.Proof.cLeaf ℝ qq7 qq391 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq606 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq391) qq191 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq391) Cash.Proof.z qq191 qq605 (@Cash.Proof.azl ℝ qq7 qq191)
   have qq607 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq33) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq31) qq175 qq604 qq606
   have qq608 := @Cash.Proof.cLeaf ℝ qq7 qq190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq609 := Cash.Proof.both _ _ _ _ _ _ _ qq605 qq608 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq610 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq391) rfl
   have qq611 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq190) rfl
   let qq612 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq190
   have qq613 := Cash.Proof.mulL _ _ _ _ _ _ qq610 qq611 (@Cash.Proof.aj ℝ qq7 qq392 qq612)
   have qq614 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq613 (Cash.L.negD _ _ 4 qq609 (Cash.L.packD _ _ qq607))
   have qq615 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq392 qq612) Cash.Proof.Kind.eq qq614
   have qq616 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq391) rfl
   have qq617 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq190) rfl
   let qq618 := Cash.Proof.leaf ⟨0, 8, 0⟩ qq391
   let qq619 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq190
   have qq620 := Cash.Proof.mulL _ _ _ _ _ _ qq616 qq617 (@Cash.Proof.aj ℝ qq7 qq618 qq619)
   have qq628 := @Cash.Proof.aLeaf ℝ qq7 qq336 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq629 := @Cash.Proof.cLeaf ℝ qq7 qq336 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let qq630 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq321
   have qq631 := Cash.Proof.left0 _ _ _ _ _ qq629 (@Cash.Proof.azl ℝ qq7 qq630)
   have qq632 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq41) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq39) qq165 qq628 qq631
   have qq633 := @Cash.Proof.cLeaf ℝ qq7 qq321 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq634 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq336) qq630 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq336) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq321) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq629 qq633 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq635 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq336) rfl
   have qq636 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq7 qq321) rfl
   let qq637 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq321
   have qq638 := Cash.Proof.mulL _ _ _ _ _ _ qq635 qq636 (@Cash.Proof.aj ℝ qq7 qq337 qq637)
   have qq639 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 1⟩) rfl) qq638 (Cash.L.negD _ _ 4 qq634 (Cash.L.packD _ _ qq632))
   have qq640 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq337 qq637) Cash.Proof.Kind.eq qq639
   have qq641 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq336) rfl
   have qq642 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq321) rfl
   let qq643 := Cash.Proof.leaf ⟨0, 128, 0⟩ qq336
   let qq644 := Cash.Proof.leaf ⟨64, 0, 0⟩ qq321
   have qq645 := Cash.Proof.mulL _ _ _ _ _ _ qq641 qq642 (@Cash.Proof.aj ℝ qq7 qq643 qq644)
   have qq646 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq647 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq646 rfl
   have qq648 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have qq649 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) qq648 (@Eq.refl Bool true)
   have qq650 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
   have qq651 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq652 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq60 qq67 (@Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq7 (⟨15625, 0, 0⟩) rfl) qq647 qq649 (Cash.Proof.left0 _ _ _ _ _ qq650 qq651) (@Eq.refl Bool true)
   have qq653 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
   have qq654 := Cash.Proof.both _ _ _ _ _ _ _ qq650 qq653 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq655 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) qq257 rfl
   have qq656 := Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) qq297 rfl
   have qq657 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq658 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 248775⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq655 qq656 qq657) (Cash.L.negD _ _ 1 qq654 (Cash.L.packD _ _ qq652))
   have qq659 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
   have qq660 := Cash.Proof.both _ _ _ _ _ _ _ qq458 qq659 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq661 := @Cash.L.unpackD ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨17857, 0, 248775⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq660 qq658)
   have qq662 := @Cash.Proof.hpos ℝ qq7 (⟨2037972992, 0, 17856⟩) rfl
   have qq663 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2037972992, 0, 17856⟩) (⟨0, 2037972992, 17856⟩) qq257 rfl
   have qq664 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨2037972992, 0, 17856⟩) (⟨8192, 0, 0⟩) qq297 rfl
   have qq665 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 2037972992, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq666 := Cash.Proof.hmul _ _ _ _ _ qq661 qq662 (Cash.Proof.mulL _ _ _ _ _ _ qq663 qq664 qq665)
   have qq667 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq640 qq645) qq666 (@Cash.Proof.both ℝ _ qq643 qq644 _ _ _ _ _ (@Cash.Proof.aj ℝ _ qq643 _) (@Cash.Proof.aj ℝ _ qq644 _) (@Cash.Proof.aj ℝ _ _ _))
   have qq668 := @Cash.Proof.aj ℝ qq7 qq196 (Cash.Proof.leaf ⟨0, 2037972992, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let qq669 := Cash.Proof.node qq618 qq600
   let qq670 := Cash.Proof.node qq196 (Cash.Proof.leaf ⟨0, 2037972992, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have qq671 := Cash.Proof.left1 _ _ _ _ _ qq668 (@Cash.Proof.aj ℝ qq7 qq669 qq670)
   let qq672 := Cash.Proof.node qq669 qq670
   have qq673 := Cash.Proof.right1 _ _ _ _ _ qq671 (@Cash.Proof.aj ℝ qq7 qq643 qq672)
   let qq674 := Cash.Proof.node qq619 qq230
   let qq675 := Cash.Proof.node qq644 (Cash.Proof.leaf ⟨8192, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let qq676 := Cash.Proof.node qq674 qq675
   have qq677 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq643 qq672) qq676
   have qq678 := Cash.Proof.both _ _ _ _ _ _ _ qq673 (@Cash.Proof.aj ℝ qq7 qq674 qq675) qq677
   let qq680 := Cash.Proof.node qq643 qq582
   have qq681 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq582 qq643) (@Cash.Proof.aj ℝ qq7 qq557 qq680)
   let qq682 := Cash.Proof.node qq557 qq680
   have qq683 := Cash.Proof.right0 _ _ _ _ _ qq681 (@Cash.Proof.aj ℝ qq7 qq682 qq672)
   have qq684 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq682 qq672) (Cash.Proof.node qq583 qq676)
   have qq685 := Cash.Proof.both _ _ _ _ _ _ _ qq683 (@Cash.Proof.aj ℝ qq7 qq583 qq676) qq684
   have qq687 := @Cash.Proof.cLeaf ℝ qq7 qq324 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have qq688 := @Cash.Proof.cLeaf ℝ qq7 qq336 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
   have qq689 := @Cash.Proof.cLeaf ℝ qq7 qq369 (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) rfl
   have qq690 := Cash.Proof.both _ _ _ _ _ _ _ qq688 qq689 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq691 := @Cash.Proof.both ℝ _ qq330 qq483 qq557 qq680 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq687 qq690 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq692 := @Cash.Proof.cLeaf ℝ qq7 qq391 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
   have qq693 := @Cash.Proof.both ℝ _ qq397 qq421 qq618 qq600 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq692 qq424 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq694 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2037972992, 0, 17856⟩) (⟨0, 2037972992, 17856⟩) rfl
   have qq695 := @Cash.Proof.right1 ℝ _ qq196 (Cash.Proof.leaf ⟨0, 2037972992, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2037972992, 0, 17856⟩ (Cash.Proof.pre
     (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z qq196 qq694 (@Cash.Proof.azr ℝ qq7 qq196)
   have qq696 := Cash.Proof.both _ _ _ _ _ _ _ qq693 qq695 (@Cash.Proof.azl ℝ qq7 qq196)
   have qq697 := Cash.Proof.both _ _ _ _ _ _ _ qq691 qq696 (@Cash.Proof.azl ℝ qq7 qq196)
   have qq698 := @Cash.Proof.cLeaf ℝ qq7 qq388 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have qq699 := @Cash.Proof.cLeaf ℝ qq7 qq353 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
   have qq700 := @Cash.Proof.both ℝ _ qq398 qq363 qq558 qq577 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq698 qq699 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq701 := @Cash.Proof.cLeaf ℝ qq7 qq190 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq702 := Cash.Proof.right0 _ _ _ _ _ qq701 (@Cash.Proof.azl ℝ qq7 qq230)
   have qq703 := @Cash.Proof.cLeaf ℝ qq7 qq321 (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
   have qq704 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 8192, 0⟩) (⟨8192, 0, 0⟩) rfl
   have qq705 := Cash.Proof.both _ _ _ _ _ _ _ qq703 qq704 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq706 := Cash.Proof.both _ _ _ _ _ _ _ qq702 qq705 (@Cash.Proof.azr ℝ qq7 qq230)
   have qq707 := @Cash.Proof.both ℝ _ qq495 qq522 qq583 qq676 Cash.Proof.z qq230 qq230 qq700 qq706 (@Cash.Proof.azl ℝ qq7 qq230)
   have qq708 := Cash.Proof.both _ _ _ _ _ _ _ qq697 qq707 (@Cash.Proof.aj ℝ qq7 qq196 qq230)
   have qq710 := Cash.Proof.both _ _ _ _ _ _ _ qq193 qq233 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq712 := fun (qq1 : ¬1 + qq2 ≤ qq5) => have qq225 := (Cash.Proof.certify _ _ _ _ qq224 (@Cash.Proof.sendGap ℝ _ ℕ _ qq5 _ (@Eq.refl Bool true) (@Cash.Proof.negLE ℕ _ _ qq5 qq1)) :); have qq239 := (fun (qq19 : Cash.L.D qq15 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq15) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq22) qq227 qq231 _ _ 5 7 qq19 (Cash.L.refute _ _ qq207) (Cash.L.packD _ _ qq225) qq237
     (@Eq.refl Bool true) :); have qq250 := (fun (qq6 : Cash.L.D qq18 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq15) (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq10)
     (@Cash.Proof.left1 ℝ _ qq15 _ qq10 _ qq15 (@Cash.Proof.cLeaf ℝ _ qq9 _ _ rfl) (@Cash.Proof.azr ℝ _ qq15)) (@Cash.Proof.left0 ℝ _ _ _ qq12 _ _ (@Cash.Proof.cLeaf ℝ _ qq11 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) _ _ 6 1
     (Cash.L.refute _ _ qq239) (@Cash.L.topD ℝ qq7 qq10) (Cash.L.negD _ _ 5 qq248 qq246) (@Cash.L.negD ℝ _ qq18 _ 2 (@Cash.Proof.both ℝ _ qq12 qq17 qq196 qq230 _ _ _ qq193 qq233 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) qq6) rfl :);
     have qq251 := (@Cash.L.unpackD ℝ qq7 qq18 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq250) :); have qq623 := (fun (qq621 : Cash.L.D qq236 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq15)
     (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq22) qq227 qq231 _ _ 5 2 (@Cash.L.topD ℝ qq7 qq15) (Cash.L.refute _ _ qq207) (Cash.L.packD _ _ qq225) (@Cash.L.negD ℝ _ qq236 _ 1 qq234 qq621) rfl :); have qq624 := (Cash.L.negD _ _ _ qq234
     (Cash.L.refute _ _ qq623) :); have qq625 := (@Cash.L.unpackD ℝ qq7 (Cash.Proof.node qq587 qq230) Cash.Proof.Kind.ge qq624 :); have qq626 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq615 qq620) qq625
     (@Cash.Proof.left1 ℝ _ qq618 qq619 _ _ _ (@Cash.Proof.right1 ℝ _ qq587 qq230 qq619 _ _ (@Cash.Proof.aj ℝ _ qq619 qq230) (@Cash.Proof.aj ℝ _ qq587 _)) (@Cash.Proof.aj ℝ _ qq618 _)) :);
     have qq627 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq603 qq626 (@Cash.Proof.both ℝ _ _ qq235 qq618 _ _ _ _ (@Cash.Proof.left0 ℝ _ qq600 qq196 qq618 _ _ (@Cash.Proof.ajs ℝ _ qq600 qq618) (@Cash.Proof.aj ℝ _ _ qq196))
     (@Cash.Proof.right0 ℝ _ qq587 _ qq235 _ _ qq232 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq679 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq627 qq667 qq678 :);
     have qq686 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq585 qq679 qq685 :); have qq709 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq525 qq686 qq708 :);
     have qq711 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq251 qq709 qq710 :); (Cash.Proof.hfalse qq711 :)
   exact Classical.byContradiction qq712)

variable (p : t.Price r)
variable (h : ∀ (w : Query (t.cat r).Sym t.clock), w.c.size ≤ t.I.M ^ 5 →
  (∀ i, t.plain r (w.c.slot i)) → p ((t.cat r).offer.query w) = q.cast.physical w)

include h

lemma role_rate : p.rkey (.seed (.win j)) = (q.win j).e :=
  (h ⟨role t j r, none, 0, .exact 1 id⟩ (role_small j) (fun _ => trivial)).trans
    (q.cast.physical_rate (.key (.win j)))

lemma ask :
    (q.cast.award j).ask (t.cat r).offer p (.single (t.cat r).tokens (.seed (.win j))) =
      (q.m.bill j).receipt.toll (q.win j) := by
  refine Finset.expect_congr rfl (fun i _ => ?_)
  let c := (role t j r).prod (q.fog j)
  let f := fun (z : c.Ω) u => (q.cast.award j).test i (z.1 u,z.2 u)
  have plain (k) : t.plain r (c.slot k) := by cases k <;> trivial
  exact (site_prod p (t.cat r).offer (role t j r) (q.fog j)
    none 0 (.exact 1 f)).trans <|
    (h ⟨c, none, 0, .exact 1 f⟩ (q.fog_small j) plain).trans (q.ray_price j i)

set_option maxHeartbeats 4000000 in
/-- If agreement on plain queries, also have winner bounds. -/
lemma direct : q.cast.Direct p where
  plain := h
  winner j := by
    rw [q.ask j p h,q.role_rate j p h]
    apply (q.near j).trans
    exact add_le_add ((q.m.bill j).receipt.merit_le_score _) (by (set_option backward.isDefEq.respectTransparency false in
                                                                  let qq2 := t.toDial
                                                                  let qq3 := qq2.I
                                                                  let qq4 := Scale.dust qq3 ^ 64
                                                                  let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                  let qq7 := qq2.n
                                                                  let qq8 : ℝ := Nat.cast qq7
                                                                  let qq9 := Cash.Proof.pre qq8 1 Cash.Proof.eps
                                                                  let qq10 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                                                                  let qq11 := Cash.Proof.pre (Cash.L.Lg qq10) 1 Cash.Proof.eps
                                                                  let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
                                                                  have qq13 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq14 := Cash.Proof.left0 _ _ _ _ _ qq13 (@Cash.Proof.azl ℝ qq6 qq10)
                                                                  have qq15 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl)
                                                                  let qq17 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
                                                                  have qq19 := @Cash.Proof.cLeaf ℝ qq6 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) qq19
                                                                  have qq21 := @Cash.Proof.normSub ℝ _ 0 qq8 Cash.Proof.z qq17 qq17 (@Cash.Proof.normZero ℝ qq6) qq20 (@Cash.Proof.azl ℝ qq6 qq17)
                                                                  let qq25 : ℝ := Nat.cast qq2.N
                                                                  let qq26 := Cash.Proof.pre qq25 10000 Cash.Proof.eps
                                                                  let qq27 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq26
                                                                  let qq45 := Cash.Proof.pre qq25 1 Cash.Proof.eps
                                                                  let qq46 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq45
                                                                  let qq48 : ℝ := Nat.cast qq3.G
                                                                  let qq49 := Cash.Proof.pre qq48 10000 Cash.Proof.eps
                                                                  let qq50 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq49
                                                                  let qq68 := Cash.Proof.pre qq48 1 Cash.Proof.eps
                                                                  let qq69 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq68
                                                                  let qq71 := qq3.L
                                                                  let qq72 := Cash.Proof.pre qq71 32 Cash.Proof.eps
                                                                  let qq73 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq72
                                                                  let qq79 := Cash.Proof.pre qq71 1 Cash.Proof.eps
                                                                  let qq80 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq79
                                                                  have qq81 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                  have qq82 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                  have qq83 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                  have qq84 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl)
                                                                    (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq81 (@Cash.Proof.hpos ℝ qq6
                                                                    (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq82 qq83
                                                                  have qq85 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                  have qq86 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                  have qq87 := Cash.L.assemble _ _ _ _ _ _ qq84 qq84 (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) qq85 qq86
                                                                  have qq88 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                                                  have qq89 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                  have qq90 := Cash.L.assemble _ _ _ _ _ _ qq87 qq88 (@Cash.Proof.hpos ℝ qq6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨15625, 0, 0⟩) rfl) qq89 (@Cash.Proof.ajs ℝ _ _ _)
                                                                  have qq91 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                  have qq92 := Cash.Proof.left0 _ _ _ _ _ qq91 (@Cash.Proof.azl ℝ qq6 qq80)
                                                                  have qq93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                  have qq94 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq93 qq15
                                                                  have qq95 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                                                  have qq96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 1000000) qq95
                                                                  have qq97 := @Cash.Proof.ajs ℝ qq6 qq80 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                                                  have qq98 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq71) qq96 qq97
                                                                  have qq99 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq98 (And.left (Dial.pay qq2))
                                                                  have qq100 := @Cash.Proof.cLeaf ℝ qq6 qq79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq101 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                    ⟨0, 1, 0⟩ qq79) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq91 qq100 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq102 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                  have qq103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq6 qq79) (@Eq.refl Bool true)
                                                                  let qq104 := Cash.Proof.leaf ⟨0, 1, 999999⟩ qq79
                                                                  have qq105 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq104
                                                                  have qq106 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq102 qq103 qq105) (Cash.L.negD _ _ 5 qq101
                                                                    (Cash.L.packD _ _ qq99))
                                                                  have qq107 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq108 := @Cash.Proof.cLeaf ℝ qq6 qq79 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                  let qq109 := Cash.Proof.leaf ⟨1, 0, 999999⟩ qq79
                                                                  have qq110 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq104 (Cash.Proof.leaf
                                                                    ⟨0, 1, 0⟩ Cash.Proof.eps) qq109 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq107 qq108 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                                                  have qq112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq79) rfl
                                                                  have qq113 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80
                                                                  have qq114 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq109 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                                                    ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq80) qq111 qq112 qq113
                                                                  have qq115 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq114 (Cash.L.negD _ _ _ qq110 qq106)
                                                                  have qq116 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq117 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                                  let qq118 := Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps
                                                                  have qq119 := @Cash.Proof.cLeaf ℝ qq6 qq118 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq120 := Cash.Proof.both _ _ _ _ _ _ _ qq119 qq117 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq121 := Cash.Proof.both _ _ _ _ _ _ _ qq116 qq120 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq122 := @Cash.L.topD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                    (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq118) (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                                  have qq124 := fun (qq78 : Cash.L.D qq80 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq80) qq90 qq92
                                                                    (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                                                    (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 qq78 qq94 qq115 (Cash.L.negD _ _ _ qq121 qq122) rfl
                                                                  have qq126 := fun (qq77 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq71 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq124) (Cash.L.refute _ _ qq124) qq77 rfl
                                                                  have qq128 := fun (qq76 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq71 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq126) (Cash.L.refute _ _ qq126) qq76 rfl
                                                                  have qq130 := fun (qq75 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq71 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq128) (Cash.L.refute _ _ qq128) qq75 rfl
                                                                  have qq132 := fun (qq74 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq71 16 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq71 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq130) (Cash.L.refute _ _ qq130) qq74 rfl
                                                                  have qq134 := fun (qq70 : Cash.L.D qq73 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq72 _ _ _ (@Cash.Proof.preB ℝ _ qq71 _ _ _ 16 16
                                                                    (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq132) (Cash.L.refute _ _ qq132) qq70 rfl
                                                                  have qq135 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq71)
                                                                  have qq136 := Cash.Proof.preB qq71 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq136 rfl
                                                                  have qq138 := Cash.Proof.preB qq71 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq138 rfl
                                                                  have qq140 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq135 qq137) qq139
                                                                  have qq141 := Cash.Proof.preB qq71 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq141 rfl
                                                                  have qq143 := Cash.Proof.preB qq71 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq143 rfl
                                                                  have qq145 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq140 qq142) qq144
                                                                  have qq146 := Cash.Proof.preB qq71 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq146 rfl
                                                                  have qq148 := @Cash.Proof.cLeaf ℝ qq6 qq72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  let qq149 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq72
                                                                  have qq150 := @Cash.Proof.normNeg ℝ _ (qq71 ^ 32) qq73 qq149 (Cash.Proof.powDouble _ _ _ _ qq145 qq147) qq148
                                                                  have qq151 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq48) qq150 (@Cash.Proof.ajs ℝ qq6 qq69 qq149)
                                                                  have qq152 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq151 (And.left (And.right (Dial.pay qq2)))
                                                                  have qq153 := @Cash.Proof.cLeaf ℝ qq6 qq72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq154 := @Cash.Proof.cLeaf ℝ qq6 qq68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  let qq155 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq68
                                                                  have qq156 := @Cash.Proof.both ℝ _ qq149 qq69 qq73 qq155 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq153 qq154 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq157 := @Cash.Proof.cLeaf ℝ qq6 qq68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq158 := @Cash.Proof.both ℝ _ qq73 qq155 qq149 qq69 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq148 qq157 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq159 := Cash.L.negD _ _ 6 qq158 (Cash.L.negD _ _ 5 qq156 (Cash.L.packD _ _ qq152))
                                                                  have qq160 := @Cash.Proof.left0 ℝ _ qq149 qq69 qq73 Cash.Proof.z qq69 qq153 (@Cash.Proof.azl ℝ qq6 qq69)
                                                                  let qq161 := Cash.Proof.pre (Cash.L.Lg qq73) 1 Cash.Proof.eps
                                                                  have qq162 := @Cash.Proof.cLeaf ℝ qq6 qq161 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  let qq163 := Cash.Proof.pre (Cash.L.Lg qq69) 1 Cash.Proof.eps
                                                                  let qq164 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq163
                                                                  have qq165 := Cash.Proof.left0 _ _ _ _ _ qq162 (@Cash.Proof.azl ℝ qq6 qq164)
                                                                  have qq166 := @Cash.Proof.cLeaf ℝ qq6 qq161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq167 := @Cash.Proof.cLeaf ℝ qq6 qq163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  let qq168 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq161
                                                                  let qq169 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq163
                                                                  have qq170 := @Cash.Proof.both ℝ _ qq168 qq169 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq161) qq164 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq166 qq167 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq171 := Cash.L.negD _ _ _ qq170 (@Cash.L.topD ℝ qq6 (Cash.Proof.node qq168 qq169))
                                                                  have qq173 := fun (qq67 : Cash.L.D qq69 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq69)
                                                                    (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq73) qq160 qq165 _ _ 5 7 qq67 (Cash.L.refute _ _ qq134) qq159 qq171 (@Eq.refl Bool true)
                                                                  have qq175 := fun (qq66 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq173) (Cash.L.refute _ _ qq173) qq66 rfl
                                                                  have qq177 := fun (qq65 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq175) (Cash.L.refute _ _ qq175) qq65 rfl
                                                                  have qq179 := fun (qq64 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq177) (Cash.L.refute _ _ qq177) qq64 rfl
                                                                  have qq181 := fun (qq63 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq179) (Cash.L.refute _ _ qq173) qq63 rfl
                                                                  have qq183 := fun (qq62 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq181) (Cash.L.refute _ _ qq181) qq62 rfl
                                                                  have qq185 := fun (qq61 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq183) (Cash.L.refute _ _ qq173) qq61 rfl
                                                                  have qq187 := fun (qq60 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq185) (Cash.L.refute _ _ qq185) qq60 rfl
                                                                  have qq189 := fun (qq59 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq187) (Cash.L.refute _ _ qq173) qq59 rfl
                                                                  have qq191 := fun (qq58 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq189) (Cash.L.refute _ _ qq189) qq58 rfl
                                                                  have qq193 := fun (qq57 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq191) (Cash.L.refute _ _ qq191) qq57 rfl
                                                                  have qq195 := fun (qq56 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq193) (Cash.L.refute _ _ qq193) qq56 rfl
                                                                  have qq197 := fun (qq55 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq195) (Cash.L.refute _ _ qq195) qq55 rfl
                                                                  have qq199 := fun (qq54 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq48 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq197) (Cash.L.refute _ _ qq173) qq54 rfl
                                                                  have qq201 := fun (qq53 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                    (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq199)
                                                                    (Cash.L.refute _ _ qq199) qq53 rfl
                                                                  have qq203 := fun (qq52 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                    (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq201)
                                                                    (Cash.L.refute _ _ qq201) qq52 rfl
                                                                  have qq205 := fun (qq51 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq48 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                    (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq203)
                                                                    (Cash.L.refute _ _ qq203) qq51 rfl
                                                                  have qq207 := fun (qq47 : Cash.L.D qq50 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq49 _ _ _ (@Cash.Proof.preB ℝ _ qq48 _ _ _ 5000 5000
                                                                    (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq205) (Cash.L.refute _ _ qq205) qq47 rfl
                                                                  have qq208 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq48)
                                                                  have qq209 := Cash.Proof.preB qq48 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq209 rfl
                                                                  have qq211 := Cash.Proof.preB qq48 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq211 rfl
                                                                  have qq213 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq208 qq210) qq212
                                                                  have qq214 := Cash.Proof.preB qq48 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq214 rfl
                                                                  have qq216 := Cash.Proof.preB qq48 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq217 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq216 rfl
                                                                  have qq218 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq213 qq215) (@Cash.Proof.normAtom ℝ qq6 qq48) qq217
                                                                  have qq219 := Cash.Proof.preB qq48 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq219 rfl
                                                                  have qq221 := Cash.Proof.preB qq48 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq221 rfl
                                                                  have qq223 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq218 qq220) (@Cash.Proof.normAtom ℝ qq6 qq48) qq222
                                                                  have qq224 := Cash.Proof.preB qq48 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq224 rfl
                                                                  have qq226 := Cash.Proof.preB qq48 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq227 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq226 rfl
                                                                  have qq228 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq223 qq225) (@Cash.Proof.normAtom ℝ qq6 qq48) qq227
                                                                  have qq229 := Cash.Proof.preB qq48 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq229 rfl
                                                                  have qq231 := Cash.Proof.preB qq48 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq232 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq231 rfl
                                                                  have qq233 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq228 qq230) qq232
                                                                  have qq234 := Cash.Proof.preB qq48 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq234 rfl
                                                                  have qq236 := Cash.Proof.preB qq48 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq236 rfl
                                                                  have qq238 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq233 qq235) qq237
                                                                  have qq239 := Cash.Proof.preB qq48 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq239 rfl
                                                                  have qq241 := Cash.Proof.powSucc _ _ _ _ _ qq238 (@Cash.Proof.normAtom ℝ qq6 qq48) qq240
                                                                  have qq242 := Cash.Proof.preB qq48 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq242 rfl
                                                                  have qq244 := Cash.Proof.preB qq48 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq244 rfl
                                                                  have qq246 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq241 qq243) qq245
                                                                  have qq247 := Cash.Proof.preB qq48 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq248 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq247 rfl
                                                                  have qq249 := Cash.Proof.preB qq48 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq250 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq249 rfl
                                                                  have qq251 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq246 qq248) qq250
                                                                  have qq252 := @Cash.Proof.cLeaf ℝ qq6 qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  let qq253 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq49
                                                                  have qq254 := @Cash.Proof.normNeg ℝ _ (qq48 ^ 10000) qq50 qq253 qq251 qq252
                                                                  have qq255 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq25) qq254 (@Cash.Proof.ajs ℝ qq6 qq46 qq253)
                                                                  have qq256 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
                                                                  have qq257 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq255 qq256
                                                                  have qq258 := @Cash.Proof.cLeaf ℝ qq6 qq49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq259 := @Cash.Proof.cLeaf ℝ qq6 qq45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  let qq260 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq45
                                                                  have qq261 := @Cash.Proof.both ℝ _ qq253 qq46 qq50 qq260 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq258 qq259 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq262 := @Cash.Proof.cLeaf ℝ qq6 qq45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq263 := @Cash.Proof.both ℝ _ qq50 qq260 qq253 qq46 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq252 qq262 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq264 := Cash.L.negD _ _ 6 qq263 (Cash.L.negD _ _ 5 qq261 (Cash.L.packD _ _ qq257))
                                                                  have qq265 := @Cash.Proof.left0 ℝ _ qq253 qq46 qq50 Cash.Proof.z qq46 qq258 (@Cash.Proof.azl ℝ qq6 qq46)
                                                                  let qq266 := Cash.Proof.pre (Cash.L.Lg qq50) 1 Cash.Proof.eps
                                                                  have qq267 := @Cash.Proof.cLeaf ℝ qq6 qq266 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  let qq268 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq46) 1 Cash.Proof.eps)
                                                                  have qq269 := Cash.Proof.left1 _ _ _ _ _ qq267 (@Cash.Proof.azr ℝ qq6 qq268)
                                                                  have qq270 := @Cash.L.topD ℝ qq6 (Cash.Proof.node qq268 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq266))
                                                                  have qq272 := fun (qq44 : Cash.L.D qq46 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq46)
                                                                    (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq50) qq265 qq269 _ _ 5 _ qq44 (Cash.L.refute _ _ qq207) qq264 qq270 (@Eq.refl Bool true)
                                                                  have qq274 := fun (qq43 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq272) (Cash.L.refute _ _ qq272) qq43 rfl
                                                                  have qq276 := fun (qq42 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq274) (Cash.L.refute _ _ qq274) qq42 rfl
                                                                  have qq278 := fun (qq41 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq276) (Cash.L.refute _ _ qq276) qq41 rfl
                                                                  have qq280 := fun (qq40 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 9 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq278) (Cash.L.refute _ _ qq272) qq40 rfl
                                                                  have qq282 := fun (qq39 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 18 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq280) (Cash.L.refute _ _ qq280) qq39 rfl
                                                                  have qq284 := fun (qq38 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 19 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq282) (Cash.L.refute _ _ qq272) qq38 rfl
                                                                  have qq286 := fun (qq37 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 38 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq284) (Cash.L.refute _ _ qq284) qq37 rfl
                                                                  have qq288 := fun (qq36 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 39 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq286) (Cash.L.refute _ _ qq272) qq36 rfl
                                                                  have qq290 := fun (qq35 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 78 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq288) (Cash.L.refute _ _ qq288) qq35 rfl
                                                                  have qq292 := fun (qq34 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 156 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq290) (Cash.L.refute _ _ qq290) qq34 rfl
                                                                  have qq294 := fun (qq33 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 312 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq292) (Cash.L.refute _ _ qq292) qq33 rfl
                                                                  have qq296 := fun (qq32 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 624 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq294) (Cash.L.refute _ _ qq294) qq32 rfl
                                                                  have qq298 := fun (qq31 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 625 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                                    (@Cash.Proof.preB ℝ _ qq25 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq296) (Cash.L.refute _ _ qq272) qq31 rfl
                                                                  have qq300 := fun (qq30 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                    (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq298)
                                                                    (Cash.L.refute _ _ qq298) qq30 rfl
                                                                  have qq302 := fun (qq29 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 2500 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                    (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq300)
                                                                    (Cash.L.refute _ _ qq300) qq29 rfl
                                                                  have qq304 := fun (qq28 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq25 5000 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _
                                                                    (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq302)
                                                                    (Cash.L.refute _ _ qq302) qq28 rfl
                                                                  have qq306 := fun (qq24 : Cash.L.D qq27 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq26 _ _ _ (@Cash.Proof.preB ℝ _ qq25 _ _ _ 5000 5000
                                                                    (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq304) (Cash.L.refute _ _ qq304) qq24 rfl
                                                                  have qq307 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq25)
                                                                  have qq308 := Cash.Proof.preB qq25 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq308 rfl
                                                                  have qq310 := Cash.Proof.preB qq25 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq311 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq310 rfl
                                                                  have qq312 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq307 qq309) qq311
                                                                  have qq313 := Cash.Proof.preB qq25 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq313 rfl
                                                                  have qq315 := Cash.Proof.preB qq25 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq316 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq315 rfl
                                                                  have qq317 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq312 qq314) (@Cash.Proof.normAtom ℝ qq6 qq25) qq316
                                                                  have qq318 := Cash.Proof.preB qq25 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq318 rfl
                                                                  have qq320 := Cash.Proof.preB qq25 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq321 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq320 rfl
                                                                  have qq322 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq317 qq319) (@Cash.Proof.normAtom ℝ qq6 qq25) qq321
                                                                  have qq323 := Cash.Proof.preB qq25 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq323 rfl
                                                                  have qq325 := Cash.Proof.preB qq25 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq325 rfl
                                                                  have qq327 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq322 qq324) (@Cash.Proof.normAtom ℝ qq6 qq25) qq326
                                                                  have qq328 := Cash.Proof.preB qq25 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq329 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq328 rfl
                                                                  have qq330 := Cash.Proof.preB qq25 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq331 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq330 rfl
                                                                  have qq332 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq327 qq329) qq331
                                                                  have qq333 := Cash.Proof.preB qq25 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq334 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq333 rfl
                                                                  have qq335 := Cash.Proof.preB qq25 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq336 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq335 rfl
                                                                  have qq337 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq332 qq334) qq336
                                                                  have qq338 := Cash.Proof.preB qq25 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq339 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq338 rfl
                                                                  have qq340 := Cash.Proof.powSucc _ _ _ _ _ qq337 (@Cash.Proof.normAtom ℝ qq6 qq25) qq339
                                                                  have qq341 := Cash.Proof.preB qq25 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq342 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq341 rfl
                                                                  have qq343 := Cash.Proof.preB qq25 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq343 rfl
                                                                  have qq345 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq340 qq342) qq344
                                                                  have qq346 := Cash.Proof.preB qq25 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq347 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq346 rfl
                                                                  have qq348 := Cash.Proof.preB qq25 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq349 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq348 rfl
                                                                  have qq350 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq345 qq347) qq349
                                                                  have qq351 := @Cash.Proof.cLeaf ℝ qq6 qq26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  let qq352 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq26
                                                                  have qq353 := @Cash.Proof.normNeg ℝ _ (qq25 ^ 10000) qq27 qq352 qq350 qq351
                                                                  have qq354 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) qq353 (@Cash.Proof.ajs ℝ qq6 qq10 qq352)
                                                                  have qq355 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
                                                                  have qq356 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq354 (And.left qq355)
                                                                  have qq357 := @Cash.Proof.cLeaf ℝ qq6 qq26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq358 := @Cash.Proof.both ℝ _ qq352 qq10 qq27 qq17 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq357 qq19 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq359 := @Cash.Proof.cLeaf ℝ qq6 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq360 := Cash.Proof.both _ _ _ _ _ _ _ qq351 qq359 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq361 := Cash.L.negD _ _ 6 qq360 (Cash.L.negD _ _ 5 qq358 (Cash.L.packD _ _ qq356))
                                                                  have qq362 := Cash.Proof.left0 _ _ _ _ _ qq357 (@Cash.Proof.azl ℝ qq6 qq10)
                                                                  let qq363 := Cash.Proof.pre (Cash.L.Lg qq27) 1 Cash.Proof.eps
                                                                  have qq364 := @Cash.Proof.cLeaf ℝ qq6 qq363 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq365 := Cash.Proof.left1 _ _ _ _ _ qq364 (@Cash.Proof.azr ℝ qq6 qq12)
                                                                  have qq366 := @Cash.L.topD ℝ qq6 (Cash.Proof.node qq12 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq363))
                                                                  have qq368 := fun (qq23 : Cash.L.D qq10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10)
                                                                    (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq27) qq362 qq365 _ _ 5 _ qq23 (Cash.L.refute _ _ qq306) qq361 qq366 (@Eq.refl Bool true)
                                                                  have qq369 := @Cash.L.weaken ℝ _ qq10 1 3 rfl (Cash.L.refute _ _ qq368)
                                                                  have qq371 := fun (qq18 : qq8 = 0) => have qq22 := (@Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq qq8 0 qq17 qq21 qq18 :); have qq370 := (Cash.L.intersect _ 4 3
                                                                    (Cash.L.packD _ _ qq22) (Cash.L.negD _ _ _ qq19 qq369) :); (Cash.L.botD _ qq370 :)
                                                                  have qq376 := fun (qq16 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq17) 1) => have qq375 := (fun (qq372 : 1 ≤ qq8) =>
                                                                    have qq373 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq8 _ qq10 _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                    (@Cash.Proof.normOne ℝ _) qq107) (@Cash.Proof.ajs ℝ _ qq10 _)) qq372 :); have qq374 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq373) (@Cash.L.negD ℝ _ _ _ 1
                                                                    (@Cash.Proof.both ℝ _ _ qq17 _ qq10 _ _ _ qq107 qq359 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) qq16) :); (Cash.L.botD _ qq374 :) :);
                                                                    (Or.elim (Cash.L.Rules.natGap qq7) qq371 qq375 :)
                                                                  have qq377 := Cash.Proof.both _ _ _ _ _ _ _ qq107 qq359 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq378 := Cash.L.negD _ _ _ qq377 (Cash.L.refute _ _ qq376)
                                                                  have qq380 := fun (qq5 : Cash.L.D qq12 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10)
                                                                    (@Cash.L.linkOne ℝ qq6 Cash.L.Rules.realLaw) qq14 (@Cash.Proof.azr ℝ qq6 qq12) _ 1 5 _ (@Cash.L.topD ℝ qq6 qq10) qq15 qq378 qq5 rfl
                                                                  have qq381 := @Cash.L.unpackD ℝ qq6 qq12 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq380)
                                                                  let qq383 := Scale.H qq3
                                                                  let qq384 := qq383⁻¹
                                                                  let qq385 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq384 64 Cash.Proof.eps)
                                                                  let qq386 := Cash.Proof.pre (Cash.L.Lg qq385) 1 Cash.Proof.eps
                                                                  let qq387 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq386
                                                                  let qq388 := Cash.Proof.pre (Real.log qq384) 1 Cash.Proof.eps
                                                                  let qq389 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq388
                                                                  let qq390 := Cash.Proof.node qq387 qq389
                                                                  have qq391 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq385
                                                                  let qq393 := Cash.Proof.pre qq384 1 Cash.Proof.eps
                                                                  let qq394 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq393
                                                                  let qq401 := Cash.Proof.pre qq383 1 Cash.Proof.eps
                                                                  have qq402 := @Cash.Proof.cLeaf ℝ qq6 qq401 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq403 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq383) qq402
                                                                  let qq404 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq401
                                                                  have qq405 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) qq403 (@Cash.Proof.azl ℝ qq6 qq404)
                                                                  let qq408 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq401
                                                                  have qq409 := @Cash.Proof.cLeaf ℝ qq6 qq401 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq410 := @Cash.Proof.left1 ℝ _ qq10 qq404 qq408 Cash.Proof.z qq10 qq409 (@Cash.Proof.azr ℝ qq6 qq10)
                                                                  have qq411 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq412 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq8) qq411 (@Cash.Proof.azr ℝ qq6 qq10)
                                                                  have qq413 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq412 (@Cash.Rules.natNonneg ℝ qq6 qq7)
                                                                  have qq414 := Cash.Proof.both _ _ _ _ _ _ _ qq359 qq402 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq415 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq383 qq8 qq408 qq17 _ (@Cash.Proof.normAtom ℝ qq6 qq383) qq20
                                                                    (@Cash.Proof.ajs ℝ _ qq408 qq17)) (And.left (And.right qq355))
                                                                  have qq416 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq383) (@Cash.Proof.normAtom ℝ _ _)
                                                                  let qq417 := Cash.Proof.pre (Real.log qq383) 1 Cash.Proof.eps
                                                                  have qq418 := @Cash.Proof.cLeaf ℝ qq6 qq417 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq419 := Cash.Proof.left1 _ _ _ _ _ qq418 (@Cash.Proof.azr ℝ qq6 qq12)
                                                                  let qq420 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq417
                                                                  let qq421 := Cash.Proof.node qq12 qq420
                                                                  have qq423 := fun (qq407 : Cash.L.D qq408 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10) qq416 qq410 qq419 5 _ 6 _
                                                                    (Cash.L.packD _ _ qq413) qq407 (Cash.L.negD _ _ 5 qq414 (Cash.L.packD _ _ qq415)) (@Cash.L.topD ℝ qq6 qq421) (@Eq.refl Bool true)
                                                                  have qq424 := Cash.L.negD _ _ _ qq402 (Cash.L.refute _ _ qq423)
                                                                  have qq426 := fun (qq400 : qq383 < 0) => have qq406 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq405 qq400 :); have qq425 := (Cash.L.intersect _ 1 6
                                                                    (Cash.L.packD _ _ qq406) qq424 :); (Cash.L.botD _ qq425 :)
                                                                  have qq428 := fun (qq395 : Cash.L.D qq394 2) => have qq399 := (fun (qq396 : 0 ≤ qq383⁻¹) => have qq397 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
                                                                    (@Cash.Proof.normSub ℝ _ _ _ qq394 _ qq394 (@Cash.Proof.invOther ℝ _ qq383 qq383 _ qq394 (@Cash.Proof.normAtom ℝ _ qq383) (@Cash.Proof.normAtom ℝ _ qq383)
                                                                    (@Cash.Proof.normAtom ℝ _ qq384)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ qq394)) qq396 :);
                                                                    have qq398 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ qq397) qq395 :); (Cash.L.botD _ qq398 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ qq6 qq383)) qq399 qq426 :)
                                                                  let qq430 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq384 2 Cash.Proof.eps)
                                                                  have qq431 := Cash.Proof.preB qq384 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq432 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq431 rfl
                                                                  let qq434 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq384 4 Cash.Proof.eps)
                                                                  have qq435 := Cash.Proof.preB qq384 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq436 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq435 rfl
                                                                  let qq438 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq384 8 Cash.Proof.eps)
                                                                  have qq439 := Cash.Proof.preB qq384 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq440 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq439 rfl
                                                                  let qq442 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq384 16 Cash.Proof.eps)
                                                                  have qq443 := Cash.Proof.preB qq384 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq444 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq443 rfl
                                                                  have qq445 := @Cash.L.packD ℝ _ qq442 Cash.Proof.Kind.ge (Cash.Proof.hsq _ _ qq444)
                                                                  let qq447 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq384 32 Cash.Proof.eps)
                                                                  have qq448 := Cash.Proof.preB qq384 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq449 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq448 rfl
                                                                  have qq450 := @Cash.L.packD ℝ _ qq447 Cash.Proof.Kind.ge (Cash.Proof.hsq _ _ qq449)
                                                                  have qq452 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq384)
                                                                  have qq453 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq452 qq432) qq436
                                                                  have qq454 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq453 qq440) qq444
                                                                  have qq455 := Cash.Proof.preB qq384 _ _ _ 32 32 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                                                  have qq456 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq455 rfl
                                                                  have qq457 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq454 qq449) qq456
                                                                  have qq458 := @Cash.Proof.cLeaf ℝ qq6 qq393 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  let qq459 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq393
                                                                  have qq460 := @Cash.Proof.normNeg ℝ _ qq384 qq394 qq459 (@Cash.Proof.normAtom ℝ qq6 qq384) qq458
                                                                  have qq461 := Cash.Proof.normSub qq4 _ _ _ _ qq457 qq460 (@Cash.Proof.aj ℝ qq6 qq385 qq459)
                                                                  have qq463 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq384) (@Cash.Proof.normAtom ℝ _ _)
                                                                  have qq464 := @Cash.Proof.cLeaf ℝ qq6 qq393 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  have qq465 := @Cash.Proof.left1 ℝ _ qq385 qq459 qq394 Cash.Proof.z qq385 qq464 (@Cash.Proof.azr ℝ qq6 qq385)
                                                                  have qq466 := @Cash.Proof.cLeaf ℝ qq6 qq388 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                  let qq467 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq388
                                                                  have qq468 := @Cash.Proof.left1 ℝ _ qq387 qq389 qq467 Cash.Proof.z qq387 qq466 (@Cash.Proof.azr ℝ qq6 qq387)
                                                                  have qq486 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 62⟩) (⟨1, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq386) (@Eq.refl Bool true)
                                                                  have qq487 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 62⟩) (⟨0, 1, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq388) rfl
                                                                  let qq488 := Cash.Proof.leaf ⟨1, 0, 62⟩ qq386
                                                                  let qq489 := Cash.Proof.leaf ⟨0, 1, 62⟩ qq388
                                                                  have qq490 := Cash.Proof.mulL _ _ _ _ _ _ qq486 qq487 (@Cash.Proof.aj ℝ qq6 qq488 qq489)
                                                                  have qq492 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq442
                                                                  have qq493 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq447
                                                                  let qq494 := Cash.Proof.pre (Cash.L.Lg qq442) 1 Cash.Proof.eps
                                                                  have qq495 := @Cash.Proof.aLeaf ℝ qq6 qq494 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  have qq496 := @Cash.Proof.cLeaf ℝ qq6 qq494 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  let qq497 := Cash.Proof.pre (Cash.L.Lg qq447) 1 Cash.Proof.eps
                                                                  have qq498 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq497)
                                                                  have qq499 := Cash.L.sqLinked _ _ _ _ _ _ qq492 qq493 qq449 qq495 (Cash.Proof.left1 _ _ _ _ _ qq496 qq498)
                                                                  have qq500 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 62⟩) (⟨0, 2, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq497) (@Eq.refl Bool true)
                                                                  have qq501 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 62⟩) (⟨4, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq494) (@Eq.refl Bool true)
                                                                  let qq502 := Cash.Proof.leaf ⟨0, 2, 62⟩ qq497
                                                                  let qq503 := Cash.Proof.leaf ⟨4, 0, 62⟩ qq494
                                                                  have qq504 := Cash.Proof.mulL _ _ _ _ _ _ qq500 qq501 (@Cash.Proof.aj ℝ qq6 qq502 qq503)
                                                                  have qq505 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq499)) qq504
                                                                  have qq509 := fun (qq507 : Cash.L.D qq421 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq10) qq416 qq410 qq419 _ _ 6 _
                                                                    (Cash.L.refute _ _ qq368) (@Cash.L.topD ℝ qq6 qq408) (Cash.L.negD _ _ 5 qq414 (Cash.L.packD _ _ qq415)) qq507 rfl
                                                                  have qq510 := @Cash.Proof.cLeaf ℝ qq6 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq511 := Cash.Proof.both _ _ _ _ _ _ _ qq510 qq418 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq512 := Cash.L.negD _ _ _ qq511 (Cash.L.refute _ _ qq509)
                                                                  let qq513 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq11
                                                                  let qq514 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq417
                                                                  have qq515 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq513 qq514) Cash.Proof.Kind.ge qq512
                                                                  have qq516 := @Cash.Proof.aLeaf ℝ qq6 qq497 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  have qq517 := @Cash.Proof.cLeaf ℝ qq6 qq497 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  have qq518 := @Cash.Proof.left1 ℝ _ qq387 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq497) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq497) Cash.Proof.z qq387 qq517 (@Cash.Proof.azr ℝ qq6 qq387)
                                                                  have qq519 := Cash.L.sqLinked _ _ _ _ _ _ qq493 qq391 qq456 qq516 qq518
                                                                  have qq520 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 62⟩) (⟨0, 1, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq386) rfl
                                                                  have qq521 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 62⟩) (⟨2, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq497) rfl
                                                                  let qq522 := Cash.Proof.leaf ⟨0, 1, 62⟩ qq386
                                                                  let qq523 := Cash.Proof.leaf ⟨2, 0, 62⟩ qq497
                                                                  have qq524 := Cash.Proof.mulL _ _ _ _ _ _ qq520 qq521 (@Cash.Proof.aj ℝ qq6 qq522 qq523)
                                                                  have qq525 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq519)) qq524
                                                                  have qq526 := Cash.Proof.hadd _ _ _ _ _ qq515 qq525 (@Cash.Proof.left0 ℝ _ qq513 qq514 _ _ _ (@Cash.Proof.ajs ℝ _ qq513 _) (@Cash.Proof.aj ℝ _ _ qq514))
                                                                  have qq527 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq430
                                                                  have qq528 := @Cash.Proof.aLeaf ℝ qq6 qq388 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  have qq529 := @Cash.Proof.cLeaf ℝ qq6 qq388 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  let qq530 := Cash.Proof.pre (Cash.L.Lg qq430) 1 Cash.Proof.eps
                                                                  let qq531 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq530
                                                                  have qq532 := Cash.Proof.left0 _ _ _ _ _ qq529 (@Cash.Proof.azl ℝ qq6 qq531)
                                                                  have qq533 := Cash.L.sqLinked _ _ _ _ _ _ qq463 qq527 qq432 qq528 qq532
                                                                  have qq534 := @Cash.Proof.cLeaf ℝ qq6 qq530 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq535 := Cash.Proof.both _ _ _ _ _ _ _ qq529 qq534 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq536 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq388) rfl
                                                                  have qq537 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq530) rfl
                                                                  have qq538 := Cash.Proof.mulL _ _ _ _ _ _ qq536 qq537 (@Cash.Proof.aj ℝ _ qq467 _)
                                                                  have qq539 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq538 (Cash.L.negD _ _ 4 qq535 (Cash.L.packD _ _ qq533))
                                                                  have qq540 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq467 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq530)) Cash.Proof.Kind.eq qq539
                                                                  have qq541 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 62⟩) (⟨64, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq388) rfl
                                                                  have qq542 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨64, 0, 62⟩) (⟨0, 32, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq530) rfl
                                                                  have qq543 := Cash.Proof.mulL _ _ _ _ _ _ qq541 qq542 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have qq544 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq438
                                                                  let qq545 := Cash.Proof.pre (Cash.L.Lg qq438) 1 Cash.Proof.eps
                                                                  have qq546 := @Cash.Proof.aLeaf ℝ qq6 qq545 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  have qq547 := @Cash.Proof.cLeaf ℝ qq6 qq545 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  have qq548 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq494)
                                                                  have qq549 := Cash.L.sqLinked _ _ _ _ _ _ qq544 qq492 qq444 qq546 (Cash.Proof.left1 _ _ _ _ _ qq547 qq548)
                                                                  have qq550 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 62⟩) (⟨0, 4, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq494) rfl
                                                                  have qq551 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 62⟩) (⟨8, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq545) (@Eq.refl Bool true)
                                                                  let qq552 := Cash.Proof.leaf ⟨0, 4, 62⟩ qq494
                                                                  let qq553 := Cash.Proof.leaf ⟨8, 0, 62⟩ qq545
                                                                  have qq554 := Cash.Proof.mulL _ _ _ _ _ _ qq550 qq551 (@Cash.Proof.aj ℝ qq6 qq552 qq553)
                                                                  have qq555 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq549)) qq554
                                                                  have qq556 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq540 qq543) qq555 (@Cash.Proof.right0 ℝ _ qq552 qq553 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ qq552 _ _
                                                                    (@Cash.Proof.aj ℝ _ _ qq552) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq553))
                                                                  let qq557 := Cash.Proof.leaf ⟨64, 0, 62⟩ qq388
                                                                  let qq558 := Cash.Proof.node qq513 qq557
                                                                  let qq559 := Cash.Proof.leaf ⟨0, 32, 62⟩ qq530
                                                                  let qq560 := Cash.Proof.node qq559 qq552
                                                                  have qq561 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq513 qq557) (@Cash.Proof.aj ℝ qq6 qq558 qq560)
                                                                  let qq562 := Cash.Proof.node qq522 qq523
                                                                  let qq563 := Cash.Proof.node qq558 qq560
                                                                  have qq564 := Cash.Proof.left1 _ _ _ _ _ qq561 (@Cash.Proof.aj ℝ qq6 qq562 qq563)
                                                                  let qq565 := Cash.Proof.node qq562 qq563
                                                                  let qq566 := Cash.Proof.node qq514 qq553
                                                                  have qq567 := Cash.Proof.both _ _ _ _ _ _ _ qq564 (@Cash.Proof.aj ℝ qq6 qq514 qq553) (@Cash.Proof.aj ℝ qq6 qq565 qq566)
                                                                  have qq568 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq526 qq556 qq567
                                                                  have qq569 := @Cash.Proof.cLeaf ℝ qq6 qq386 (⟨1, 0, 62⟩) (⟨0, 1, 62⟩) rfl
                                                                  have qq570 := @Cash.Proof.cLeaf ℝ qq6 qq497 (⟨0, 2, 62⟩) (⟨2, 0, 62⟩) rfl
                                                                  have qq571 := @Cash.Proof.both ℝ _ qq488 qq502 qq522 qq523 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq569 qq570 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq572 := @Cash.Proof.cLeaf ℝ qq6 qq494 (⟨4, 0, 62⟩) (⟨0, 4, 62⟩) rfl
                                                                  have qq573 := @Cash.Proof.right1 ℝ _ qq559 qq552 qq503 Cash.Proof.z qq559 qq572 (@Cash.Proof.azr ℝ qq6 qq559)
                                                                  have qq574 := @Cash.Proof.aLeaf ℝ qq6 qq388 (⟨0, 1, 62⟩) (⟨64, 0, 62⟩) (⟨1, 0, 0⟩) rfl
                                                                  let qq575 := Cash.Proof.node qq513 qq467
                                                                  have qq576 := @Cash.Proof.right1 ℝ _ qq513 qq557 qq489 qq467 qq575 qq574 (@Cash.Proof.aj ℝ qq6 qq513 qq467)
                                                                  have qq577 := Cash.Proof.both _ _ _ _ _ _ _ qq576 qq573 (@Cash.Proof.aj ℝ qq6 qq575 qq559)
                                                                  let qq578 := Cash.Proof.node qq575 qq559
                                                                  have qq579 := Cash.Proof.both _ _ _ _ _ _ _ qq571 qq577 (@Cash.Proof.azl ℝ qq6 qq578)
                                                                  have qq580 := @Cash.Proof.right0 ℝ _ qq565 qq566 (Cash.Proof.node (Cash.Proof.node qq488 qq502) (Cash.Proof.node qq489 qq503)) qq578 (Cash.Proof.node qq578 qq566) qq579
                                                                    (@Cash.Proof.aj ℝ qq6 qq578 qq566)
                                                                  have qq582 := Cash.Proof.both _ _ _ _ _ _ _ qq466 qq418 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq583 := @Cash.Proof.cLeaf ℝ qq6 qq417 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq584 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq583
                                                                  have qq585 := @Cash.Proof.cLeaf ℝ qq6 qq388 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq586 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq585
                                                                  have qq587 := Cash.Proof.normSub _ _ _ _ _ qq584 qq586 (@Cash.Proof.ajs ℝ qq6 qq420 qq389)
                                                                  have qq588 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq587 (And.right (And.right (Cash.L.Rules.inv qq383)))
                                                                  have qq589 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq467 qq514) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq582 (Cash.L.packD _ _ qq588))
                                                                  have qq590 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq388) rfl
                                                                  have qq591 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq417) rfl
                                                                  have qq592 := Cash.Proof.mulL _ _ _ _ _ _ qq590 qq591 (@Cash.Proof.aj ℝ qq6 qq389 qq420)
                                                                  have qq593 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq434
                                                                  have qq594 := @Cash.Proof.aLeaf ℝ qq6 qq530 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  have qq595 := @Cash.Proof.cLeaf ℝ qq6 qq530 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  let qq596 := Cash.Proof.pre (Cash.L.Lg qq434) 1 Cash.Proof.eps
                                                                  let qq597 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq596
                                                                  have qq598 := Cash.Proof.left0 _ _ _ _ _ qq595 (@Cash.Proof.azl ℝ qq6 qq597)
                                                                  have qq599 := Cash.L.sqLinked _ _ _ _ _ _ qq527 qq593 qq436 qq594 qq598
                                                                  have qq600 := @Cash.Proof.cLeaf ℝ qq6 qq596 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq601 := Cash.Proof.both _ _ _ _ _ _ _ qq595 qq600 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq602 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq530) rfl
                                                                  have qq603 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq596) rfl
                                                                  have qq604 := Cash.Proof.mulL _ _ _ _ _ _ qq602 qq603 (@Cash.Proof.aj ℝ _ qq531 _)
                                                                  have qq605 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq604 (Cash.L.negD _ _ 4 qq601 (Cash.L.packD _ _ qq599))
                                                                  have qq606 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq531 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq596)) Cash.Proof.Kind.eq qq605
                                                                  have qq607 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 62⟩) (⟨32, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq530) rfl
                                                                  have qq608 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨32, 0, 62⟩) (⟨0, 16, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq596) rfl
                                                                  have qq609 := Cash.Proof.mulL _ _ _ _ _ _ qq607 qq608 (@Cash.Proof.aj ℝ _ _ _)
                                                                  have qq610 := @Cash.Proof.aLeaf ℝ qq6 qq596 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  have qq611 := @Cash.Proof.cLeaf ℝ qq6 qq596 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                  let qq612 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq545
                                                                  have qq613 := Cash.Proof.left0 _ _ _ _ _ qq611 (@Cash.Proof.azl ℝ qq6 qq612)
                                                                  have qq614 := Cash.L.sqLinked _ _ _ _ _ _ qq593 qq544 qq440 qq610 qq613
                                                                  have qq615 := @Cash.Proof.cLeaf ℝ qq6 qq545 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                  have qq616 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq596) qq612 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq596) (Cash.Proof.leaf
                                                                    ⟨0, 1, 0⟩ qq545) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq611 qq615 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq617 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq596) rfl
                                                                  have qq618 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq545) rfl
                                                                  let qq619 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq545
                                                                  have qq620 := Cash.Proof.mulL _ _ _ _ _ _ qq617 qq618 (@Cash.Proof.aj ℝ qq6 qq597 qq619)
                                                                  have qq621 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq620 (Cash.L.negD _ _ 4 qq616 (Cash.L.packD _ _ qq614))
                                                                  have qq622 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq597 qq619) Cash.Proof.Kind.eq qq621
                                                                  have qq623 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 62⟩) (⟨16, 0, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq596) rfl
                                                                  have qq624 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨16, 0, 62⟩) (⟨0, 8, 62⟩) (@Cash.Proof.epsR ℝ qq6 qq545) rfl
                                                                  let qq625 := Cash.Proof.leaf ⟨0, 8, 62⟩ qq545
                                                                  have qq626 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨16, 0, 62⟩ qq596) qq625
                                                                  have qq627 := Cash.Proof.heqMul _ _ _ qq622 (Cash.Proof.mulL _ _ _ _ _ _ qq623 qq624 qq626)
                                                                  have qq628 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq606 qq609) qq627 (@Cash.Proof.left1 ℝ _ _ _ _ qq625 _ (@Cash.Proof.right0 ℝ _ _ qq625 _ _ qq625
                                                                    (@Cash.Proof.cLeaf ℝ _ qq596 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq625)) (@Cash.Proof.aj ℝ _ _ qq625))
                                                                  have qq629 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq589 qq592) qq628 (@Cash.Proof.both ℝ _ qq389 qq420 _ qq625 _ _ _
                                                                    (@Cash.Proof.aj ℝ _ qq389 _) (@Cash.Proof.aj ℝ _ qq420 qq625) (@Cash.Proof.aj ℝ _ _ _))
                                                                  have qq630 := @Cash.Proof.cLeaf ℝ qq6 qq545 (⟨8, 0, 62⟩) (⟨0, 8, 62⟩) rfl
                                                                  have qq631 := @Cash.Proof.both ℝ _ qq514 qq553 qq420 qq625 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq583 qq630 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                                                  have qq632 := @Cash.Proof.left1 ℝ _ qq513 qq467 qq389 Cash.Proof.z qq513 qq585 (@Cash.Proof.azr ℝ qq6 qq513)
                                                                  have qq633 := @Cash.Proof.cLeaf ℝ qq6 qq530 (⟨0, 32, 62⟩) (⟨32, 0, 62⟩) rfl
                                                                  have qq634 := @Cash.Proof.both ℝ _ qq575 qq559 qq389 (Cash.Proof.leaf ⟨32, 0, 62⟩ qq530) qq513 Cash.Proof.z qq513 qq632 qq633 (@Cash.Proof.azr ℝ qq6 qq513)
                                                                  have qq635 := Cash.Proof.both _ _ _ _ _ _ _ qq634 qq631 (@Cash.Proof.azr ℝ qq6 qq513)
                                                                  have qq638 := fun (qq1 : ¬qq4 ≤ Scale.dust qq3) => have qq462 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq461 (@Cash.Proof.negLE ℝ _ qq4 _ qq1) :); have qq470 := (fun
                                                                    (qq451 : Cash.L.D qq385 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq391 qq463 qq465 qq468 _ _ 1 _ qq451 (Cash.L.refute _ _ qq428) (Cash.L.packD _ _ qq462)
                                                                    (@Cash.L.topD ℝ qq6 qq390) (@Eq.refl Bool true) :); have qq472 := (fun (qq446 : Cash.L.D qq447 6) => Cash.L.Product.conflict _ _ _ qq456 _ 5 _ qq446 qq450
                                                                    (Cash.L.refute _ _ qq470) (@Eq.refl Bool true) :); have qq474 := (fun (qq441 : Cash.L.D qq442 6) => Cash.L.Product.conflict _ _ _ qq449 _ 5 _ qq441 qq445
                                                                    (Cash.L.refute _ _ qq472) (@Eq.refl Bool true) :); have qq476 := (fun (qq437 : Cash.L.D qq438 6) => Cash.L.Product.conflict _ _ _ qq444 _ 5 _ qq437 (Cash.L.packD _ _
                                                                    (Cash.Proof.hsq _ _ qq440)) (Cash.L.refute _ _ qq474) (@Eq.refl Bool true) :); have qq478 := (fun (qq433 : Cash.L.D qq434 6) =>
                                                                    Cash.L.Product.conflict _ _ _ qq440 _ 5 _ qq433 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq436)) (Cash.L.refute _ _ qq476) (@Eq.refl Bool true) :); have qq480 := (fun
                                                                    (qq429 : Cash.L.D qq430 6) => Cash.L.Product.conflict _ _ _ qq436 _ 5 _ qq429 (Cash.L.packD _ _ (Cash.Proof.hsq _ _ qq432)) (Cash.L.refute _ _ qq478)
                                                                    (@Eq.refl Bool true) :); have qq482 := (fun (qq392 : Cash.L.D qq394 6) => Cash.L.Product.conflict _ _ _ qq432 _ _ _ qq392 (Cash.L.refute _ _ qq428)
                                                                    (Cash.L.refute _ _ qq480) (@Eq.refl Bool true) :); have qq484 := (fun (qq382 : Cash.L.D qq390 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq391 qq463 qq465 qq468 _ _ 1 _
                                                                    (@Cash.L.topD ℝ qq6 qq385) (Cash.L.refute _ _ qq482) (Cash.L.packD _ _ qq462) qq382 (@Eq.refl Bool true) :); have qq485 := (@Cash.L.unpackD ℝ qq6 qq390 Cash.Proof.Kind.gt
                                                                    (Cash.L.refute _ _ qq484) :); have qq491 := (Cash.Proof.hmul _ _ _ _ _ qq485 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 62⟩) rfl) qq490 :);
                                                                    have qq506 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq491 qq505 (@Cash.Proof.both ℝ _ qq488 qq489 qq502 qq503 _ _ _ (@Cash.Proof.aj ℝ _ qq488 qq502)
                                                                    (@Cash.Proof.aj ℝ _ qq489 qq503) (@Cash.Proof.aj ℝ _ _ _)) :); have qq581 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq506 qq568 qq580 :);
                                                                    have qq636 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq581 qq629 qq635 :);
                                                                    have qq637 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq381 qq636 qq510 :); (Cash.Proof.hfalse qq637 :)
                                                                  exact Classical.byContradiction qq638))
