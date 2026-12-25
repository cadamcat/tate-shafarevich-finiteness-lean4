-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.CastingCall
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Still
public import OAI.NumberTheory.RankCircuits.Frost.Shard

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate DeskTheory

lemma subadd {F : Flow} [Flow.Laws F] {I A : Type} [Finite I]
    (c : Flow.Ctx F) (f : c.Ω → I → A) :
    c.ent f ≤ ∑ᶠ i, c.ent (fun a => f a i) := by
  let := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype]
  exact Frost.subarray ..

namespace Scenery

variable {z : Scenery} {r : Shard}

lemma seating {F : Flow} [Flow.Laws F] {A : Type} (c : Flow.Ctx F) (f : c.Ω → z.Seat r → A)
    (x : ℝ) (h : ∀ v, c.ent (fun a => f a v) ≤ (z.aperture v).mass * (z.par * x)) :
    c.ent f / z.stage.E r ≤ x := by
  rw [div_le_iff₀' (z.stage.E_pos _), ← z.audience_par, mul_assoc,audience,finsum_mul]
  exact (subadd c f).trans (FSum.le h)

variable {I : Type} [Fintype I] {s : I → Stamp} {x : ℝ}

theorem Reach.quiet [PrismAPI] [Spectrum.WAPI] [Laws z.theater.P]
    (h : z.Reach s x) (over : z.kit.surcharge ≤ z.N)
    {α : Type} {d : Desk z.theater.P α} {f : α → z.Song r}
    (tag : ∀ i v, z.Hears d (s i) (fun a => f a v))
    (soft : ∀ a v, z.Soft x (f a v)) :
    d.H f / z.stage.E r ≤ 1/z.n := by
  refine seating d.ctx f _ (fun v => ?_)
  apply (h.still over (fun i => tag i v) (fun a => soft a v)).trans
  rw [par,mul_assoc,mul_one_div_cancel (show (z.n : ℝ) ≠ 0 from z.stage.n_pos.ne'),mul_one,
    mul_comm z.rods]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one ?_ ?_ (by decide)).trans
    (z.seat_floor v)) z.rods_pos.le
  · exact z.dial.eps_pos.le
  · (set_option backward.isDefEq.respectTransparency false in
     let qq2 := z.dial.eps
     let qq4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let qq5 := z.dial.M
     let qq6 := Cash.Proof.pre qq5 10000 Cash.Proof.eps
     let qq7 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq6
     let qq8 := Cash.Proof.pre (Cash.L.Lg qq7) 1 Cash.Proof.eps
     let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
     let qq10 := qq2⁻¹
     let qq11 := Cash.Proof.pre (Real.log qq10) 1 Cash.Proof.eps
     let qq12 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq11
     have qq14 := Cash.Proof.preB qq5 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 rfl
     let qq17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 5000 Cash.Proof.eps)
     have qq18 := Cash.Proof.preB qq5 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq18 rfl
     let qq21 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 2500 Cash.Proof.eps)
     have qq22 := Cash.Proof.preB qq5 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq22 rfl
     let qq25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 1250 Cash.Proof.eps)
     have qq26 := Cash.Proof.preB qq5 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq26 rfl
     let qq29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 625 Cash.Proof.eps)
     have qq30 := Cash.Proof.preB qq5 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq30 rfl
     let qq33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 624 Cash.Proof.eps)
     have qq34 := Cash.Proof.preB qq5 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq34 rfl
     let qq37 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 312 Cash.Proof.eps)
     have qq38 := Cash.Proof.preB qq5 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq38 rfl
     let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 156 Cash.Proof.eps)
     have qq42 := Cash.Proof.preB qq5 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq42 rfl
     let qq45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 78 Cash.Proof.eps)
     have qq46 := Cash.Proof.preB qq5 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq46 rfl
     let qq49 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 39 Cash.Proof.eps)
     have qq50 := Cash.Proof.preB qq5 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq50 rfl
     let qq53 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 38 Cash.Proof.eps)
     have qq54 := Cash.Proof.preB qq5 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 rfl
     let qq57 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 19 Cash.Proof.eps)
     have qq58 := Cash.Proof.preB qq5 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq58 rfl
     let qq61 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 18 Cash.Proof.eps)
     have qq62 := Cash.Proof.preB qq5 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq62 rfl
     let qq65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 9 Cash.Proof.eps)
     have qq66 := Cash.Proof.preB qq5 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq66 rfl
     let qq69 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 8 Cash.Proof.eps)
     have qq70 := Cash.Proof.preB qq5 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq70 rfl
     let qq73 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 4 Cash.Proof.eps)
     have qq74 := Cash.Proof.preB qq5 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq74 rfl
     let qq77 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 2 Cash.Proof.eps)
     have qq78 := Cash.Proof.preB qq5 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps)
     have qq79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq78 rfl
     let qq81 := Cash.Proof.pre qq5 1 Cash.Proof.eps
     let qq82 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq81
     have qq83 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq84 := @Cash.Proof.aLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
     have qq85 := @Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have qq86 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq87 := @Cash.Proof.aLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have qq88 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
       (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq85 (@Cash.Proof.hpos ℝ qq4 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) qq86 qq87
     have qq89 := Cash.L.assemble _ _ _ _ _ _ qq88 qq88 (@Cash.Proof.hpos ℝ qq4 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq4 (⟨8, 0, 0⟩) rfl) qq83 qq84
     have qq90 := @Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
     have qq91 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq92 := Cash.L.assemble _ _ _ _ _ _ qq89 qq90 (@Cash.Proof.hpos ℝ qq4 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq4 (⟨15625, 0, 0⟩) rfl) qq91 (@Cash.Proof.aj ℝ _ _ _)
     have qq93 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have qq94 := Cash.Proof.left0 _ _ _ _ _ qq93 (@Cash.Proof.azl ℝ qq4 qq82)
     have qq95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq96 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl)
     have qq97 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq4 (⟨1000000, 0, 0⟩) rfl) qq95 qq96
     have qq98 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have qq99 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq4 1000000) qq98
     have qq100 := @Cash.Proof.ajs ℝ qq4 qq82 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
     have qq101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq5) qq99 qq100
     have qq102 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq101 (Dial.M_large z.dial)
     have qq103 := @Cash.Proof.cLeaf ℝ qq4 qq81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq104 := Cash.Proof.both _ _ _ _ _ _ _ qq93 qq103 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq105 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq4 qq81) rfl
     have qq107 := Cash.Proof.mulL _ _ _ _ _ _ qq105 qq106 (@Cash.Proof.aj ℝ _ _ _)
     have qq108 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 999999⟩) rfl) qq107 (Cash.L.negD _ _ 5 qq104 (Cash.L.packD _ _ qq102))
     have qq109 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq110 := @Cash.Proof.cLeaf ℝ qq4 qq81 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have qq111 := Cash.Proof.both _ _ _ _ _ _ _ qq109 qq110 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq112 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq81) rfl
     have qq114 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq82
     have qq115 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq4 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq112 qq113 qq114) (Cash.L.negD _ _ _ qq111 qq108)
     have qq116 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have qq117 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq118 := Cash.Proof.both _ _ _ _ _ _ _ qq116 qq117 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     let qq119 := Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps
     let qq120 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq119
     have qq121 := Cash.Proof.left1 _ _ _ _ _ qq118 (@Cash.Proof.azr ℝ qq4 qq120)
     let qq122 := Cash.Proof.node qq120 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have qq124 := fun (qq80 : Cash.L.D qq82 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq82) qq92 qq94 qq121 _ _ _ _ qq80 qq97 qq115 (@Cash.L.topD ℝ qq4 qq122) (@Eq.refl Bool true)
     have qq126 := fun (qq76 : Cash.L.D qq77 6) => Cash.L.Product.conflict _ _ _ qq79 _ _ _ (Cash.L.refute _ _ qq124) (Cash.L.refute _ _ qq124) qq76 rfl
     have qq128 := fun (qq72 : Cash.L.D qq73 6) => Cash.L.Product.conflict _ _ _ qq75 _ _ _ (Cash.L.refute _ _ qq126) (Cash.L.refute _ _ qq126) qq72 rfl
     have qq130 := fun (qq68 : Cash.L.D qq69 6) => Cash.L.Product.conflict _ _ _ qq71 _ _ _ (Cash.L.refute _ _ qq128) (Cash.L.refute _ _ qq128) qq68 rfl
     have qq132 := fun (qq64 : Cash.L.D qq65 6) => Cash.L.Product.conflict _ _ _ qq67 _ _ _ (Cash.L.refute _ _ qq130) (Cash.L.refute _ _ qq124) qq64 rfl
     have qq134 := fun (qq60 : Cash.L.D qq61 6) => Cash.L.Product.conflict _ _ _ qq63 _ _ _ (Cash.L.refute _ _ qq132) (Cash.L.refute _ _ qq132) qq60 rfl
     have qq136 := fun (qq56 : Cash.L.D qq57 6) => Cash.L.Product.conflict _ _ _ qq59 _ _ _ (Cash.L.refute _ _ qq134) (Cash.L.refute _ _ qq124) qq56 rfl
     have qq138 := fun (qq52 : Cash.L.D qq53 6) => Cash.L.Product.conflict _ _ _ qq55 _ _ _ (Cash.L.refute _ _ qq136) (Cash.L.refute _ _ qq136) qq52 rfl
     have qq140 := fun (qq48 : Cash.L.D qq49 6) => Cash.L.Product.conflict _ _ _ qq51 _ _ _ (Cash.L.refute _ _ qq138) (Cash.L.refute _ _ qq124) qq48 rfl
     have qq142 := fun (qq44 : Cash.L.D qq45 6) => Cash.L.Product.conflict _ _ _ qq47 _ _ _ (Cash.L.refute _ _ qq140) (Cash.L.refute _ _ qq140) qq44 rfl
     have qq144 := fun (qq40 : Cash.L.D qq41 6) => Cash.L.Product.conflict _ _ _ qq43 _ _ _ (Cash.L.refute _ _ qq142) (Cash.L.refute _ _ qq142) qq40 rfl
     have qq146 := fun (qq36 : Cash.L.D qq37 6) => Cash.L.Product.conflict _ _ _ qq39 _ _ _ (Cash.L.refute _ _ qq144) (Cash.L.refute _ _ qq144) qq36 rfl
     have qq148 := fun (qq32 : Cash.L.D qq33 6) => Cash.L.Product.conflict _ _ _ qq35 _ _ _ (Cash.L.refute _ _ qq146) (Cash.L.refute _ _ qq146) qq32 rfl
     have qq150 := fun (qq28 : Cash.L.D qq29 6) => Cash.L.Product.conflict _ _ _ qq31 _ _ _ (Cash.L.refute _ _ qq148) (Cash.L.refute _ _ qq124) qq28 rfl
     have qq152 := fun (qq24 : Cash.L.D qq25 6) => Cash.L.Product.conflict _ _ _ qq27 _ _ _ (Cash.L.refute _ _ qq150) (Cash.L.refute _ _ qq150) qq24 rfl
     have qq154 := fun (qq20 : Cash.L.D qq21 6) => Cash.L.Product.conflict _ _ _ qq23 _ _ _ (Cash.L.refute _ _ qq152) (Cash.L.refute _ _ qq152) qq20 rfl
     have qq156 := fun (qq16 : Cash.L.D qq17 6) => Cash.L.Product.conflict _ _ _ qq19 _ _ _ (Cash.L.refute _ _ qq154) (Cash.L.refute _ _ qq154) qq16 rfl
     have qq158 := fun (qq13 : Cash.L.D qq7 6) => Cash.L.Product.conflict _ _ _ qq15 _ _ _ (Cash.L.refute _ _ qq156) (Cash.L.refute _ _ qq156) qq13 rfl
     have qq159 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq4 qq5)
     have qq160 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq159 qq79) qq75
     have qq161 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq160 qq71) (@Cash.Proof.normAtom ℝ qq4 qq5) qq67
     have qq162 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq161 qq63) (@Cash.Proof.normAtom ℝ qq4 qq5) qq59
     have qq163 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq162 qq55) (@Cash.Proof.normAtom ℝ qq4 qq5) qq51
     have qq164 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq163 qq47) qq43
     have qq165 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq164 qq39) qq35
     have qq166 := Cash.Proof.powSucc _ _ _ _ _ qq165 (@Cash.Proof.normAtom ℝ qq4 qq5) qq31
     have qq167 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq166 qq27) qq23
     have qq168 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq167 qq19) qq15
     have qq169 := @Cash.Proof.cLeaf ℝ qq4 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq170 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq10) (Cash.Proof.normNeg _ _ _ qq168 qq169) (@Cash.Proof.ajs ℝ _ _ _)
     have qq171 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq170 (Dial.M_eps' z.dial)
     have qq172 := @Cash.Proof.cLeaf ℝ qq4 qq6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq173 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq10 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq174 := Cash.Proof.both _ _ _ _ _ _ _ qq172 qq173 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq176 := fun (qq3 : Cash.L.D (Cash.Proof.node qq9 qq12) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq7) (@Cash.L.linkGiven ℝ _ _ qq10 _ _ (@Cash.Proof.normAtom ℝ _ qq10)
       (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ qq7 _ _ _ qq7 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ qq7)) (@Cash.Proof.left1 ℝ _ qq9 qq12 _ _ qq9 (@Cash.Proof.cLeaf ℝ _ qq11 _ _ rfl)
       (@Cash.Proof.azr ℝ _ qq9)) _ _ 6 _ (Cash.L.refute _ _ qq158) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 qq174 (Cash.L.packD _ _ qq171)) qq3 rfl
     have qq177 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq178 := @Cash.Proof.cLeaf ℝ qq4 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq179 := Cash.Proof.both _ _ _ _ _ _ _ qq177 qq178 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq180 := Cash.L.negD _ _ _ qq179 (Cash.L.refute _ _ qq176)
     let qq181 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
     have qq182 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8) qq181) Cash.Proof.Kind.ge qq180
     have qq183 := @Cash.Proof.hpos ℝ qq4 (⟨100000000, 0, 69314718⟩) rfl
     have qq184 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq185 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have qq186 := Cash.L.log2Upper _ _ qq85 (Cash.Proof.left1 _ _ _ _ _ qq184 qq185)
     have qq187 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq188 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq189 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq188 rfl
     have qq190 := Cash.Proof.mulL _ _ _ _ _ _ qq187 qq189 (@Cash.Proof.aj ℝ _ _ _)
     have qq191 := Cash.L.posScaleD _ _ _ 1 qq183 qq190 (Cash.L.packD _ _ qq186)
     have qq192 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq191
     have qq193 := @Cash.Proof.hpos ℝ qq4 (⟨427504694996232486039, 0, 44642499⟩) rfl
     have qq194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 44642499⟩) (⟨427504694996232486039, 0, 44642499⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq195 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 44642499⟩) (⟨0, 246703558011240000, 17856⟩) qq188 rfl
     have qq196 := Cash.Proof.mulL _ _ _ _ _ _ qq194 qq195 (@Cash.Proof.aj ℝ _ _ _)
     let qq197 := Cash.Proof.pre (Cash.L.Lg qq65) 1 Cash.Proof.eps
     have qq198 := @Cash.Proof.aLeaf ℝ qq4 qq197 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq199 := @Cash.Proof.cLeaf ℝ qq4 qq197 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let qq200 := Cash.Proof.pre (Cash.L.Lg qq61) 1 Cash.Proof.eps
     let qq201 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq200
     have qq202 := Cash.Proof.left1 _ _ _ _ _ qq199 (@Cash.Proof.azr ℝ qq4 qq201)
     have qq203 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq65) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq61) qq63 qq198 qq202
     have qq204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq200) (@Eq.refl Bool true)
     have qq205 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq197) (@Eq.refl Bool true)
     have qq206 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨512, 0, 0⟩ qq200) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq197)
     have qq207 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq203)) (Cash.Proof.mulL _ _ _ _ _ _ qq204 qq205 qq206)
     let qq208 := Cash.Proof.pre (Cash.L.Lg qq17) 1 Cash.Proof.eps
     have qq209 := @Cash.Proof.aLeaf ℝ qq4 qq208 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq210 := @Cash.Proof.cLeaf ℝ qq4 qq208 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let qq211 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq208
     have qq212 := @Cash.Proof.left1 ℝ _ qq9 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq208) qq211 Cash.Proof.z qq9 qq210 (@Cash.Proof.azr ℝ qq4 qq9)
     have qq213 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq17) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq7) qq15 qq209 qq212
     have qq214 := Cash.Proof.hadd _ _ _ _ _ qq207 (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq213)) (@Cash.Proof.both ℝ _ _ _ qq9 _ _ _ _ (@Cash.Proof.aj ℝ _ _ qq9) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     let qq215 := Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps
     have qq216 := @Cash.Proof.aLeaf ℝ qq4 qq215 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq217 := @Cash.Proof.cLeaf ℝ qq4 qq215 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let qq218 := Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps
     let qq219 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq218
     have qq220 := Cash.Proof.left1 _ _ _ _ _ qq217 (@Cash.Proof.azr ℝ qq4 qq219)
     have qq221 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq41) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq37) qq39 qq216 qq220
     have qq222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq218) (@Eq.refl Bool true)
     have qq223 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq215) (@Eq.refl Bool true)
     have qq224 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨32, 0, 0⟩ qq218) (Cash.Proof.leaf ⟨0, 64, 0⟩ qq215)
     have qq225 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq221)) (Cash.Proof.mulL _ _ _ _ _ _ qq222 qq223 qq224)
     let qq226 := Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps
     have qq227 := @Cash.Proof.aLeaf ℝ qq4 qq226 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq228 := @Cash.Proof.cLeaf ℝ qq4 qq226 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq229 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq215)
     have qq230 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq45) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq41) qq43 qq227 (Cash.Proof.left1 _ _ _ _ _ qq228 qq229)
     have qq231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq215) rfl
     have qq232 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq226) (@Eq.refl Bool true)
     have qq233 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨64, 0, 0⟩ qq215) (Cash.Proof.leaf ⟨0, 128, 0⟩ qq226)
     have qq234 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq230)) (Cash.Proof.mulL _ _ _ _ _ _ qq231 qq232 qq233)
     have qq235 := Cash.Proof.hadd _ _ _ _ _ qq225 qq234 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq215 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have qq236 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq214 qq235 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have qq237 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq192 qq193 qq196) qq236 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have qq240 := fun (qq238 : Cash.L.D qq122 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq82) qq92 qq94 qq121 _ _ _ _ (@Cash.L.topD ℝ qq4 qq82) qq97 qq115 qq238 rfl
     have qq241 := @Cash.L.unpackD ℝ qq4 qq122 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq240)
     have qq242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq119) (@Eq.refl Bool true)
     have qq243 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 60000, 0⟩) qq188 rfl
     have qq244 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq245 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) qq244 (@Eq.refl Bool true)
     have qq246 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 60000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq247 := Cash.Proof.leaf ⟨10000, 0, 0⟩ qq119
     have qq248 := @Cash.Proof.aj ℝ qq4 qq247 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 60000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre
       (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
     have qq249 := Cash.Proof.mulL _ _ _ _ _ _ qq242 (Cash.Proof.mulL _ _ _ _ _ _ qq243 qq245 qq246) qq248
     have qq250 := Cash.Proof.hmul _ _ _ _ _ qq241 (@Cash.Proof.hpos ℝ qq4 (⟨10000, 0, 0⟩) rfl) qq249
     let qq251 := Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps
     have qq252 := @Cash.Proof.aLeaf ℝ qq4 qq251 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq253 := @Cash.Proof.cLeaf ℝ qq4 qq251 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let qq254 := Cash.Proof.pre (Cash.L.Lg qq21) 1 Cash.Proof.eps
     let qq255 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq254
     have qq256 := Cash.Proof.left1 _ _ _ _ _ qq253 (@Cash.Proof.azr ℝ qq4 qq255)
     have qq257 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq25) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq21) qq23 qq252 qq256
     have qq258 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq254) (@Eq.refl Bool true)
     have qq259 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq251) (@Eq.refl Bool true)
     let qq260 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq254
     let qq261 := Cash.Proof.leaf ⟨0, 8, 0⟩ qq251
     have qq262 := Cash.Proof.mulL _ _ _ _ _ _ qq258 qq259 (@Cash.Proof.aj ℝ qq4 qq260 qq261)
     have qq263 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq257)) qq262
     have qq264 := @Cash.Proof.cLeaf ℝ qq4 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq265 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Real.log qq10)) qq264
     let qq266 := Cash.Proof.pre (Real.log qq2) 1 Cash.Proof.eps
     have qq267 := @Cash.Proof.cLeaf ℝ qq4 qq266 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq268 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Real.log qq2)) qq267
     let qq269 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq266
     have qq270 := Cash.Proof.normSub _ _ _ _ _ qq268 qq265 (@Cash.Proof.ajs ℝ qq4 qq269 qq12)
     have qq271 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq270 (And.right (And.right (Cash.L.Rules.inv qq2)))
     have qq272 := @Cash.Proof.cLeaf ℝ qq4 qq266 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq273 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq266
     have qq274 := @Cash.Proof.both ℝ _ qq12 qq269 qq181 qq273 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq178 qq272 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq275 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node qq181 qq273) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq274 (Cash.L.packD _ _ qq271))
     have qq276 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq11) rfl
     have qq277 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq266) (@Eq.refl Bool true)
     have qq278 := @Cash.Proof.mulL ℝ _ qq181 qq273 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq12 qq269 (Cash.Proof.node qq12 qq269) qq276 qq277 (@Cash.Proof.aj ℝ qq4 qq12 qq269)
     have qq279 := @Cash.Proof.aLeaf ℝ qq4 qq218 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq280 := @Cash.Proof.cLeaf ℝ qq4 qq218 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let qq281 := Cash.Proof.pre (Cash.L.Lg qq33) 1 Cash.Proof.eps
     let qq282 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq281
     have qq283 := Cash.Proof.left0 _ _ _ _ _ qq280 (@Cash.Proof.azl ℝ qq4 qq282)
     have qq284 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq37) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq33) qq35 qq279 qq283
     have qq285 := @Cash.Proof.cLeaf ℝ qq4 qq281 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq286 := Cash.Proof.both _ _ _ _ _ _ _ qq280 qq285 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq287 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq218) rfl
     have qq288 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq281) rfl
     let qq289 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq281
     have qq290 := Cash.Proof.mulL _ _ _ _ _ _ qq287 qq288 (@Cash.Proof.aj ℝ qq4 qq219 qq289)
     have qq291 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq290 (Cash.L.negD _ _ 4 qq286 (Cash.L.packD _ _ qq284))
     have qq292 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node qq219 qq289) Cash.Proof.Kind.eq qq291
     have qq293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq218) rfl
     have qq294 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq281) rfl
     let qq295 := Cash.Proof.leaf ⟨0, 32, 0⟩ qq218
     let qq296 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq281
     have qq297 := Cash.Proof.mulL _ _ _ _ _ _ qq293 qq294 (@Cash.Proof.aj ℝ qq4 qq295 qq296)
     have qq298 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq275 qq278) (Cash.Proof.heqMul _ _ _ qq292 qq297) (@Cash.Proof.left0 ℝ _ qq12 qq269 _ _ _ (@Cash.Proof.right1 ℝ _ qq295 qq296 qq12 _ _ (@Cash.Proof.aj ℝ _ qq12 qq296)
       (@Cash.Proof.aj ℝ _ qq295 _)) (@Cash.Proof.aj ℝ _ _ qq269))
     have qq299 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq263 qq298 (@Cash.Proof.both ℝ _ qq260 qq261 _ qq269 _ _ _ (@Cash.Proof.right1 ℝ _ qq295 _ qq260 _ _ (@Cash.Proof.aj ℝ _ qq260 _) (@Cash.Proof.aj ℝ _ qq295 _))
       (@Cash.Proof.aj ℝ _ qq261 qq269) (@Cash.Proof.aj ℝ _ _ _))
     let qq300 := Cash.Proof.node qq12 qq296
     let qq301 := Cash.Proof.node qq260 qq300
     let qq302 := Cash.Proof.node qq247 qq301
     have qq303 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq4 qq247 qq301) (@Cash.Proof.aj ℝ qq4 qq295 qq302)
     have qq304 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨0, 60000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq261
     let qq305 := Cash.Proof.node qq261 (Cash.Proof.leaf ⟨0, 60000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq306 := @Cash.Proof.aj ℝ qq4 qq305 (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq307 := Cash.Proof.node qq305 (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq308 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq304 qq306) (@Cash.Proof.aj ℝ qq4 qq307 qq269)
     have qq309 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq295 qq302) (Cash.Proof.node qq307 qq269)
     have qq310 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq250 qq299 (Cash.Proof.both _ _ _ _ _ _ _ qq303 qq308 qq309)
     have qq311 := @Cash.Proof.aLeaf ℝ qq4 qq254 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq312 := @Cash.Proof.cLeaf ℝ qq4 qq254 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq313 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq208)
     have qq314 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq21) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq17) qq19 qq311 (Cash.Proof.left0 _ _ _ _ _ qq312 qq313)
     have qq315 := @Cash.Proof.cLeaf ℝ qq4 qq208 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq316 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq254) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq208) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq254) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq208) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq312 qq315
       (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq317 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq254) rfl
     have qq318 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq208) (@Eq.refl Bool true)
     let qq319 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq208
     have qq320 := Cash.Proof.mulL _ _ _ _ _ _ qq317 qq318 (@Cash.Proof.aj ℝ qq4 qq255 qq319)
     have qq321 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq320 (Cash.L.negD _ _ 4 qq316 (Cash.L.packD _ _ qq314))
     have qq322 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node qq255 qq319) Cash.Proof.Kind.eq qq321
     have qq323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq254) rfl
     have qq324 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq208) rfl
     let qq325 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq254
     have qq326 := Cash.Proof.mulL _ _ _ _ _ _ qq323 qq324 (@Cash.Proof.aj ℝ qq4 qq325 qq211)
     let qq328 := Cash.Proof.pre (Cash.L.Lg qq57) 1 Cash.Proof.eps
     let qq329 := Cash.Proof.node qq201 (Cash.Proof.node qq120 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq328))
     have qq330 := @Cash.Proof.cLeaf ℝ qq4 qq200 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq331 := @Cash.Proof.cLeaf ℝ qq4 qq119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq332 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq328
     have qq333 := Cash.Proof.left0 _ _ _ _ _ qq331 (@Cash.Proof.azl ℝ qq4 qq332)
     have qq334 := Cash.Proof.both _ _ _ _ _ _ _ qq330 qq333 (@Cash.Proof.azl ℝ qq4 qq332)
     have qq335 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq61) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq82) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq57) qq59
       (@Cash.Proof.aj ℝ qq4 qq201 qq120) qq334
     have qq336 := @Cash.L.weaken ℝ _ qq57 1 3 rfl (Cash.L.refute _ _ qq136)
     have qq337 := @Cash.Proof.cLeaf ℝ qq4 qq200 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq338 := @Cash.Proof.cLeaf ℝ qq4 qq119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq339 := @Cash.Proof.cLeaf ℝ qq4 qq328 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq340 := @Cash.Proof.both ℝ _ qq120 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq328) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq119) qq332 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq338 qq339 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq341 := Cash.Proof.both _ _ _ _ _ _ _ qq337 qq340 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq343 := fun (qq327 : Cash.L.D qq329 3) => Cash.L.orClash _ _ _ _ qq335 qq336 (Cash.L.negD _ _ _ qq341 qq327)
     have qq344 := @Cash.L.unpackD ℝ qq4 qq329 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq343)
     have qq345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq200) rfl
     have qq346 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq119) rfl
     have qq347 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq328) rfl
     let qq348 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq119
     let qq349 := Cash.Proof.leaf ⟨512, 0, 0⟩ qq328
     have qq350 := Cash.Proof.mulL _ _ _ _ _ _ qq346 qq347 (@Cash.Proof.aj ℝ qq4 qq348 qq349)
     let qq351 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq200
     have qq352 := @Cash.Proof.aj ℝ qq4 qq351 (Cash.Proof.node qq348 qq349)
     have qq353 := Cash.Proof.heqMul _ _ _ qq344 (Cash.Proof.mulL _ _ _ _ _ _ qq345 qq350 qq352)
     have qq354 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq322 qq326) qq353 (@Cash.Proof.right1 ℝ _ qq351 _ _ _ _ (@Cash.Proof.both ℝ _ qq325 qq211 qq348 qq349 _ _ _ (@Cash.Proof.ajs ℝ _ qq325 qq348)
       (@Cash.Proof.aj ℝ _ qq211 qq349) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ qq351 _))
     let qq355 := Cash.Proof.pre (Cash.L.Lg qq49) 1 Cash.Proof.eps
     have qq356 := @Cash.Proof.aLeaf ℝ qq4 qq355 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq357 := @Cash.Proof.cLeaf ℝ qq4 qq355 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq358 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq226)
     have qq359 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq49) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq45) qq47 qq356 (Cash.Proof.left1 _ _ _ _ _ qq357 qq358)
     have qq360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq226) rfl
     have qq361 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq355) (@Eq.refl Bool true)
     let qq362 := Cash.Proof.leaf ⟨128, 0, 0⟩ qq226
     let qq363 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq355
     have qq364 := Cash.Proof.mulL _ _ _ _ _ _ qq360 qq361 (@Cash.Proof.aj ℝ qq4 qq362 qq363)
     have qq365 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq359)) qq364
     let qq367 := Cash.Proof.pre (Cash.L.Lg qq69) 1 Cash.Proof.eps
     let qq368 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq367
     let qq369 := Cash.Proof.node (Cash.Proof.node qq120 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq197)) qq368
     have qq370 := @Cash.Proof.cLeaf ℝ qq4 qq367 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq371 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq197
     have qq372 := Cash.Proof.left0 _ _ _ _ _ qq331 (@Cash.Proof.azl ℝ qq4 qq371)
     have qq373 := Cash.Proof.both _ _ _ _ _ _ _ qq372 qq370 (@Cash.Proof.azr ℝ qq4 qq371)
     have qq374 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq69) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq82) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq65) qq67
       (@Cash.Proof.ajs ℝ qq4 qq368 qq120) qq373
     have qq375 := @Cash.L.weaken ℝ _ qq65 1 3 rfl (Cash.L.refute _ _ qq132)
     have qq376 := @Cash.Proof.cLeaf ℝ qq4 qq367 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq377 := @Cash.Proof.cLeaf ℝ qq4 qq197 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq378 := @Cash.Proof.both ℝ _ qq120 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq197) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq119) qq371 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq338 qq377 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq379 := Cash.Proof.both _ _ _ _ _ _ _ qq378 qq376 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq381 := fun (qq366 : Cash.L.D qq369 3) => Cash.L.orClash _ _ _ _ qq374 qq375 (Cash.L.negD _ _ _ qq379 qq366)
     have qq382 := @Cash.L.unpackD ℝ qq4 qq369 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq381)
     have qq383 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq367) rfl
     have qq384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq119) rfl
     have qq385 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq197) rfl
     let qq386 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq119
     let qq387 := Cash.Proof.leaf ⟨1024, 0, 0⟩ qq197
     have qq388 := Cash.Proof.mulL _ _ _ _ _ _ qq384 qq385 (@Cash.Proof.aj ℝ qq4 qq386 qq387)
     let qq389 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq367
     have qq390 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq386 qq387) qq389
     have qq391 := Cash.Proof.heqMul _ _ _ qq382 (Cash.Proof.mulL _ _ _ _ _ _ qq388 qq383 qq390)
     have qq392 := Cash.Proof.hadd _ _ _ _ _ qq365 qq391 (@Cash.Proof.both ℝ _ qq362 qq363 _ qq389 _ _ _ (@Cash.Proof.right1 ℝ _ qq386 qq387 qq362 _ _ (@Cash.Proof.aj ℝ _ qq362 qq387) (@Cash.Proof.aj ℝ _ qq386 _))
       (@Cash.Proof.aj ℝ _ qq363 qq389) (@Cash.Proof.aj ℝ _ _ _))
     let qq393 := Cash.Proof.pre (Cash.L.Lg qq77) 1 Cash.Proof.eps
     have qq394 := @Cash.Proof.aLeaf ℝ qq4 qq393 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq395 := @Cash.Proof.cLeaf ℝ qq4 qq393 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let qq396 := Cash.Proof.pre (Cash.L.Lg qq73) 1 Cash.Proof.eps
     let qq397 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq396
     have qq398 := Cash.Proof.left1 _ _ _ _ _ qq395 (@Cash.Proof.azr ℝ qq4 qq397)
     have qq399 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq77) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq73) qq75 qq394 qq398
     have qq400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq396) (@Eq.refl Bool true)
     have qq401 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq393) (@Eq.refl Bool true)
     let qq402 := Cash.Proof.leaf ⟨2048, 0, 0⟩ qq396
     let qq403 := Cash.Proof.leaf ⟨0, 4096, 0⟩ qq393
     have qq404 := Cash.Proof.mulL _ _ _ _ _ _ qq400 qq401 (@Cash.Proof.aj ℝ qq4 qq402 qq403)
     have qq405 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq399)) qq404
     have qq406 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq392 qq405 (@Cash.Proof.both ℝ _ _ _ qq402 qq403 _ _ _ (@Cash.Proof.left1 ℝ _ qq386 _ qq402 _ _ (@Cash.Proof.aj ℝ _ _ qq402) (@Cash.Proof.aj ℝ _ qq386 _))
       (@Cash.Proof.ajs ℝ _ _ qq403) (@Cash.Proof.aj ℝ _ _ _))
     have qq407 := @Cash.Proof.aLeaf ℝ qq4 qq119 (⟨0, 512, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1536, 0⟩) rfl
     let qq408 := Cash.Proof.leaf ⟨0, 1536, 0⟩ qq119
     have qq409 := Cash.Proof.left0 _ _ _ _ _ qq407 (@Cash.Proof.aj ℝ qq4 qq408 qq325)
     let qq410 := Cash.Proof.node qq211 qq349
     let qq411 := Cash.Proof.node (Cash.Proof.node qq362 qq387) qq402
     let qq412 := Cash.Proof.node qq408 qq325
     let qq413 := Cash.Proof.node qq410 qq411
     have qq414 := Cash.Proof.both _ _ _ _ _ _ _ qq409 (@Cash.Proof.aj ℝ qq4 qq410 qq411) (@Cash.Proof.aj ℝ qq4 qq412 qq413)
     let qq415 := Cash.Proof.node qq412 qq413
     have qq416 := Cash.Proof.left1 _ _ _ _ _ qq414 (@Cash.Proof.aj ℝ qq4 qq351 qq415)
     have qq417 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq351 qq415) (Cash.Proof.node qq403 (Cash.Proof.node qq363 qq389))
     have qq418 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq354 qq406 (Cash.Proof.right0 _ _ _ _ _ qq416 qq417)
     have qq419 := @Cash.Proof.aLeaf ℝ qq4 qq119 (⟨10000, 0, 0⟩) (⟨0, 1536, 0⟩) (⟨8464, 0, 0⟩) rfl
     have qq420 := @Cash.Proof.cLeaf ℝ qq4 qq254 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have qq421 := @Cash.Proof.left0 ℝ _ qq260 qq300 qq325 Cash.Proof.z qq300 qq420 (@Cash.Proof.azl ℝ qq4 qq300)
     let qq422 := Cash.Proof.leaf ⟨8464, 0, 0⟩ qq119
     have qq423 := Cash.Proof.both _ _ _ _ _ _ _ qq419 qq421 (@Cash.Proof.aj ℝ qq4 qq422 qq300)
     let qq424 := Cash.Proof.node qq422 qq300
     have qq425 := Cash.Proof.right0 _ _ _ _ _ qq423 (@Cash.Proof.aj ℝ qq4 qq424 qq413)
     let qq426 := Cash.Proof.node qq351 qq295
     let qq427 := Cash.Proof.node qq424 qq413
     have qq428 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq4 qq295 qq351) qq425 (@Cash.Proof.aj ℝ qq4 qq426 qq427)
     let qq429 := Cash.Proof.node qq363 qq269
     have qq430 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq4 qq269 qq363) (@Cash.Proof.aj ℝ qq4 qq429 qq389)
     let qq431 := Cash.Proof.node qq403 qq307
     let qq432 := Cash.Proof.node qq429 qq389
     have qq433 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq4 qq307 qq403) qq430 (@Cash.Proof.aj ℝ qq4 qq431 qq432)
     have qq434 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq426 qq427) (Cash.Proof.node qq431 qq432)
     have qq435 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq310 qq418 (Cash.Proof.both _ _ _ _ _ _ _ qq428 qq433 qq434)
     have qq436 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499⟩ Cash.Proof.eps) qq9
     have qq437 := @Cash.Proof.cLeaf ℝ qq4 qq218 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
     have qq438 := @Cash.Proof.cLeaf ℝ qq4 qq200 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
     have qq439 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨512, 0, 0⟩ qq200) qq9 qq351 Cash.Proof.z qq9 qq438 (@Cash.Proof.azl ℝ qq4 qq9)
     have qq440 := Cash.Proof.both _ _ _ _ _ _ _ qq439 qq437 (@Cash.Proof.azr ℝ qq4 qq9)
     have qq441 := @Cash.Proof.right0 ℝ _ qq211 qq349 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq208) Cash.Proof.z qq349 qq210 (@Cash.Proof.azl ℝ qq4 qq349)
     have qq442 := @Cash.Proof.cLeaf ℝ qq4 qq226 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
     have qq443 := @Cash.Proof.cLeaf ℝ qq4 qq197 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
     have qq444 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 128, 0⟩ qq226) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq197) qq362 qq387 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq442 qq443 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq445 := Cash.Proof.right0 _ _ _ _ _ qq444 (@Cash.Proof.azl ℝ qq4 qq402)
     have qq446 := Cash.Proof.both _ _ _ _ _ _ _ qq441 qq445 (@Cash.Proof.aj ℝ qq4 qq349 qq402)
     have qq447 := @Cash.Proof.aj ℝ qq4 qq424 (Cash.Proof.node qq349 qq402)
     have qq448 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq440 qq436) (Cash.Proof.right1 _ _ _ _ _ qq446 qq447) (@Cash.Proof.aj ℝ _ _ _)
     have qq449 := @Cash.Proof.aLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 246703558011240000, 17856⟩) (⟨0, 60000, 0⟩) (⟨0, 246703559082660000, 17856⟩) rfl
     have qq450 := @Cash.Proof.aj ℝ qq4 qq261 (Cash.Proof.leaf ⟨0, 246703559082660000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq451 := Cash.Proof.node qq261 (Cash.Proof.leaf ⟨0, 246703559082660000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq452 := @Cash.Proof.aj ℝ qq4 qq451 (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq453 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq449 qq450) qq452
     let qq454 := Cash.Proof.node qq451 (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq455 := Cash.Proof.right1 _ _ _ _ _ qq453 (@Cash.Proof.aj ℝ qq4 qq403 qq454)
     have qq456 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq403 qq454) qq432
     have qq457 := Cash.Proof.both _ _ _ _ _ _ _ qq448 (Cash.Proof.right0 _ _ _ _ _ qq455 qq456) (@Cash.Proof.aj ℝ _ _ _)
     have qq458 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq237 qq435 qq457
     have qq459 := @Cash.Proof.aLeaf ℝ qq4 qq119 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq460 := @Cash.Proof.cLeaf ℝ qq4 qq119 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq461 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq393)
     have qq462 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq82) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq77) qq79 qq459 (Cash.Proof.left0 _ _ _ _ _ qq460 qq461)
     have qq463 := @Cash.Proof.cLeaf ℝ qq4 qq393 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq464 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq119) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq393) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq119) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq393) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq460 qq463
       (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq465 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq119) rfl
     have qq466 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq393) rfl
     let qq467 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq393
     have qq468 := Cash.Proof.mulL _ _ _ _ _ _ qq465 qq466 (@Cash.Proof.aj ℝ qq4 qq120 qq467)
     have qq469 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq468 (Cash.L.negD _ _ 4 qq464 (Cash.L.packD _ _ qq462))
     have qq470 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node qq120 qq467) Cash.Proof.Kind.eq qq469
     have qq471 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq119) rfl
     have qq472 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq393) rfl
     let qq473 := Cash.Proof.leaf ⟨4096, 0, 0⟩ qq393
     have qq474 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 8192, 0⟩ qq119) qq473
     have qq475 := Cash.Proof.heqMul _ _ _ qq470 (Cash.Proof.mulL _ _ _ _ _ _ qq471 qq472 qq474)
     let qq477 := Cash.Proof.pre (Cash.L.Lg qq29) 1 Cash.Proof.eps
     let qq478 := Cash.Proof.node (Cash.Proof.node qq120 qq282) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq477)
     have qq479 := @Cash.Proof.cLeaf ℝ qq4 qq281 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq480 := Cash.Proof.both _ _ _ _ _ _ _ qq331 qq479 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     let qq481 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq477
     have qq482 := Cash.Proof.left0 _ _ _ _ _ qq480 (@Cash.Proof.azl ℝ qq4 qq481)
     have qq483 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq33) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq82) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq29) qq31
       (@Cash.Proof.ajs ℝ qq4 qq282 qq120) qq482
     have qq484 := @Cash.L.weaken ℝ _ qq29 1 3 rfl (Cash.L.refute _ _ qq150)
     have qq486 := fun (qq476 : Cash.L.D qq478 3) => Cash.L.orClash _ _ _ _ qq483 qq484 (@Cash.L.negD ℝ _ qq478 _ 3 (@Cash.Proof.both ℝ _ _ _ _ qq481 _ _ _ (@Cash.Proof.both ℝ _ qq120 qq282 _ _ _ _ _ qq338 qq285
       (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ qq477 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) qq476)
     have qq487 := @Cash.L.unpackD ℝ qq4 qq478 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq486)
     have qq488 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq477) rfl
     have qq489 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq119) rfl
     have qq490 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq281) rfl
     let qq491 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq119
     let qq492 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq281
     have qq493 := Cash.Proof.mulL _ _ _ _ _ _ qq489 qq490 (@Cash.Proof.aj ℝ qq4 qq491 qq492)
     let qq494 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq477
     have qq495 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq491 qq492) qq494
     have qq496 := Cash.Proof.heqMul _ _ _ qq487 (Cash.Proof.mulL _ _ _ _ _ _ qq493 qq488 qq495)
     have qq497 := @Cash.Proof.aLeaf ℝ qq4 qq119 (⟨0, 8192, 0⟩) (⟨0, 16, 0⟩) (⟨0, 8208, 0⟩) rfl
     let qq498 := Cash.Proof.leaf ⟨0, 8208, 0⟩ qq119
     have qq499 := Cash.Proof.right0 _ _ _ _ _ qq497 (@Cash.Proof.aj ℝ qq4 qq498 qq492)
     let qq500 := Cash.Proof.node qq498 qq492
     have qq501 := @Cash.Proof.aj ℝ qq4 qq500 (Cash.Proof.node qq473 qq494)
     have qq502 := Cash.Proof.both _ _ _ _ _ _ _ qq499 (@Cash.Proof.aj ℝ qq4 qq473 qq494) qq501
     have qq503 := @Cash.Proof.aLeaf ℝ qq4 qq477 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq504 := @Cash.Proof.cLeaf ℝ qq4 qq477 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq505 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq251)
     have qq506 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq29) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq25) qq27 qq503 (Cash.Proof.left0 _ _ _ _ _ qq504 qq505)
     have qq507 := @Cash.Proof.cLeaf ℝ qq4 qq251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq508 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq477) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq251) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq477) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq251) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq504 qq507
       (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq509 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq477) rfl
     have qq510 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq251) rfl
     let qq511 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq251
     have qq512 := Cash.Proof.mulL _ _ _ _ _ _ qq509 qq510 (@Cash.Proof.aj ℝ qq4 qq481 qq511)
     have qq513 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq512 (Cash.L.negD _ _ 4 qq508 (Cash.L.packD _ _ qq506))
     have qq514 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node qq481 qq511) Cash.Proof.Kind.eq qq513
     have qq515 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq477) rfl
     have qq516 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq251) rfl
     let qq517 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq477
     let qq518 := Cash.Proof.leaf ⟨8, 0, 0⟩ qq251
     have qq519 := Cash.Proof.mulL _ _ _ _ _ _ qq515 qq516 (@Cash.Proof.aj ℝ qq4 qq517 qq518)
     have qq520 := @Cash.Proof.hpos ℝ qq4 (⟨50000000, 0, 34657358⟩) rfl
     have qq521 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have qq522 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq523 := Cash.L.log2Lower _ _ qq85 (Cash.Proof.left0 _ _ _ _ _ qq521 qq522)
     have qq524 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq525 := Cash.Proof.both _ _ _ _ _ _ _ qq521 qq524 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq526 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq527 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq188 rfl
     have qq528 := Cash.Proof.mulL _ _ _ _ _ _ qq526 qq527 (@Cash.Proof.aj ℝ _ _ _)
     have qq529 := Cash.L.posScaleD _ _ _ 2 qq520 qq528 (Cash.L.negD _ _ 1 qq525 (Cash.L.packD _ _ qq523))
     have qq530 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have qq531 := Cash.Proof.both _ _ _ _ _ _ _ qq109 qq530 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq532 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq531 qq529)
     have qq533 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 44642499⟩) (⟨0, 427504694996232486039, 44642499⟩) (@Cash.Proof.epsL ℝ qq4 Cash.Proof.eps) rfl
     have qq534 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 44642499⟩) (⟨246703561570420000, 0, 17856⟩) qq188 rfl
     have qq535 := Cash.Proof.mulL _ _ _ _ _ _ qq533 qq534 (@Cash.Proof.aj ℝ _ _ _)
     have qq536 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq514 qq519) (Cash.Proof.hmul _ _ _ _ _ qq532 qq193 qq535) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ qq517 qq518 _ _ _
       (@Cash.Proof.aj ℝ _ qq518 _) (@Cash.Proof.aj ℝ _ qq517 _)) (@Cash.Proof.aj ℝ _ _ _))
     have qq537 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq538 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq537 rfl
     have qq539 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have qq540 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) qq539 (@Eq.refl Bool true)
     have qq541 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
     have qq542 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq543 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq85 qq90 (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq4 (⟨15625, 0, 0⟩) rfl) qq538 qq540 (Cash.Proof.left0 _ _ _ _ _ qq541 qq542) (@Eq.refl Bool true)
     have qq544 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨17857, 0, 0⟩) (⟨0, 17857, 0⟩) rfl
     have qq545 := Cash.Proof.both _ _ _ _ _ _ _ qq541 qq544 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq546 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) qq188 rfl
     have qq547 := Cash.Proof.mLeaf _ _ _ (⟨0, 17857, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 248775⟩) qq244 rfl
     have qq548 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 17857, 248775⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq549 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 248775⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq546 qq547 qq548) (Cash.L.negD _ _ 1 qq545 (Cash.L.packD _ _ qq543))
     have qq550 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) rfl
     have qq551 := Cash.Proof.both _ _ _ _ _ _ _ qq524 qq550 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq552 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨17857, 0, 248775⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq551 qq549)
     have qq553 := @Cash.Proof.hpos ℝ qq4 (⟨2487760000, 0, 17856⟩) rfl
     have qq554 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2487760000, 0, 17856⟩) (⟨0, 2487760000, 17856⟩) qq188 rfl
     have qq555 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 248775⟩) (⟨2487760000, 0, 17856⟩) (⟨10000, 0, 0⟩) qq244 rfl
     have qq556 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 2487760000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq557 := Cash.Proof.hmul _ _ _ _ _ qq552 qq553 (Cash.Proof.mulL _ _ _ _ _ _ qq554 qq555 qq556)
     have qq558 := @Cash.Proof.aLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨246703561570420000, 0, 17856⟩) (⟨0, 2487760000, 17856⟩) (⟨246703559082660000, 0, 17856⟩) rfl
     have qq559 := @Cash.Proof.aj ℝ qq4 qq518 (Cash.Proof.leaf ⟨246703559082660000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let qq560 := Cash.Proof.node qq518 (Cash.Proof.leaf ⟨246703559082660000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq561 := @Cash.Proof.aj ℝ qq4 qq560 (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq562 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq558 qq559) qq561
     let qq563 := Cash.Proof.node qq560 (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have qq564 := Cash.Proof.left1 _ _ _ _ _ qq562 (@Cash.Proof.aj ℝ qq4 qq517 qq563)
     have qq565 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 427504694996232486039, 44642499⟩ Cash.Proof.eps) (Cash.Proof.node qq517 qq563)
     have qq566 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq536 qq557 (Cash.Proof.left1 _ _ _ _ _ qq564 qq565)
     have qq567 := @Cash.Proof.ajs ℝ qq4 qq500 (Cash.Proof.leaf ⟨0, 427504694996232486039, 44642499⟩ Cash.Proof.eps)
     have qq568 := @Cash.Proof.cLeaf ℝ qq4 qq477 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
     have qq569 := @Cash.Proof.left1 ℝ _ qq473 qq494 qq517 Cash.Proof.z qq473 qq568 (@Cash.Proof.azr ℝ qq4 qq473)
     let qq570 := Cash.Proof.node qq473 qq563
     have qq571 := @Cash.Proof.right0 ℝ _ qq517 qq563 (Cash.Proof.node qq473 qq494) qq473 qq570 qq569 (@Cash.Proof.aj ℝ qq4 qq473 qq563)
     have qq572 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 427504694996232486039, 44642499⟩ Cash.Proof.eps) qq500) qq570
     have qq573 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hadd _ _ _ _ _ qq475 qq496 qq502) qq566 (Cash.Proof.both _ _ _ _ _ _ _ qq567 qq571 qq572)
     have qq574 := @Cash.Proof.aLeaf ℝ qq4 qq328 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq575 := @Cash.Proof.cLeaf ℝ qq4 qq328 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let qq576 := Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps
     let qq577 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq576
     have qq578 := Cash.Proof.left0 _ _ _ _ _ qq575 (@Cash.Proof.azl ℝ qq4 qq577)
     have qq579 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq57) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq53) qq55 qq574 qq578
     have qq580 := @Cash.Proof.cLeaf ℝ qq4 qq576 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq581 := Cash.Proof.both _ _ _ _ _ _ _ qq575 qq580 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq582 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq328) rfl
     have qq583 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq576) rfl
     have qq584 := Cash.Proof.mulL _ _ _ _ _ _ qq582 qq583 (@Cash.Proof.aj ℝ _ qq332 _)
     have qq585 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq584 (Cash.L.negD _ _ 4 qq581 (Cash.L.packD _ _ qq579))
     have qq586 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node qq332 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq576)) Cash.Proof.Kind.eq qq585
     have qq587 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq328) rfl
     have qq588 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq576) rfl
     have qq589 := Cash.Proof.mulL _ _ _ _ _ _ qq587 qq588 (@Cash.Proof.aj ℝ _ _ _)
     let qq591 := Cash.Proof.node qq120 (Cash.Proof.node qq577 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq355))
     have qq592 := @Cash.Proof.cLeaf ℝ qq4 qq576 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq593 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq355)
     have qq594 := Cash.Proof.both _ _ _ _ _ _ _ qq331 (Cash.Proof.left0 _ _ _ _ _ qq592 qq593) qq593
     have qq595 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq53) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq82) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq49) qq51
       (@Cash.Proof.ajs ℝ qq4 qq577 qq120) qq594
     have qq596 := @Cash.L.weaken ℝ _ qq49 1 3 rfl (Cash.L.refute _ _ qq140)
     have qq597 := @Cash.Proof.cLeaf ℝ qq4 qq355 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq598 := @Cash.Proof.both ℝ _ qq577 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq355) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq576) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq355) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq580 qq597 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq599 := Cash.Proof.both _ _ _ _ _ _ _ qq338 qq598 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq601 := fun (qq590 : Cash.L.D qq591 3) => Cash.L.orClash _ _ _ _ qq595 qq596 (Cash.L.negD _ _ _ qq599 qq590)
     have qq602 := @Cash.L.unpackD ℝ qq4 qq591 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq601)
     have qq603 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq119) rfl
     have qq604 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq576) rfl
     have qq605 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq355) rfl
     let qq606 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq576
     let qq607 := Cash.Proof.leaf ⟨256, 0, 0⟩ qq355
     have qq608 := Cash.Proof.mulL _ _ _ _ _ _ qq604 qq605 (@Cash.Proof.aj ℝ qq4 qq606 qq607)
     have qq609 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 256, 0⟩ qq119) (Cash.Proof.node qq606 qq607)
     have qq610 := Cash.Proof.heqMul _ _ _ qq602 (Cash.Proof.mulL _ _ _ _ _ _ qq603 qq608 qq609)
     have qq611 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq586 qq589) qq610 (@Cash.Proof.both ℝ _ _ _ _ _ _ qq607 _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.right0 ℝ _ qq606 qq607 _ _ qq607 (@Cash.Proof.cLeaf ℝ _ qq576 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq607)) (@Cash.Proof.aj ℝ _ _ qq607))
     have qq614 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq615 := Cash.Proof.pre qq2 1 Cash.Proof.eps
     have qq616 := @Cash.Proof.cLeaf ℝ qq4 qq615 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq617 := Cash.Proof.both _ _ _ _ _ _ _ qq614 qq616 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq618 := @Cash.Proof.cLeaf ℝ qq4 qq615 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq619 := Cash.Proof.both _ _ _ _ _ _ _ qq109 qq618 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq621 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normAtom ℝ qq4 (Real.log qq2))
     let qq622 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq615
     have qq623 := Cash.Proof.left0 _ _ _ _ _ qq614 (@Cash.Proof.azl ℝ qq4 qq622)
     have qq628 := @Cash.Proof.aLeaf ℝ qq4 qq396 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq629 := @Cash.Proof.cLeaf ℝ qq4 qq396 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq630 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq396) qq368 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq396) Cash.Proof.z qq368 qq629 (@Cash.Proof.azl ℝ qq4 qq368)
     have qq631 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq73) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq69) qq71 qq628 qq630
     have qq632 := Cash.Proof.both _ _ _ _ _ _ _ qq629 qq376 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq633 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq396) rfl
     have qq634 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq367) rfl
     let qq635 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq367
     have qq636 := Cash.Proof.mulL _ _ _ _ _ _ qq633 qq634 (@Cash.Proof.aj ℝ qq4 qq397 qq635)
     have qq637 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq636 (Cash.L.negD _ _ 4 qq632 (Cash.L.packD _ _ qq631))
     have qq638 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node qq397 qq635) Cash.Proof.Kind.eq qq637
     have qq639 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq396) rfl
     have qq640 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq367) rfl
     let qq641 := Cash.Proof.leaf ⟨0, 2048, 0⟩ qq396
     let qq642 := Cash.Proof.leaf ⟨1024, 0, 0⟩ qq367
     have qq643 := Cash.Proof.mulL _ _ _ _ _ _ qq639 qq640 (@Cash.Proof.aj ℝ qq4 qq641 qq642)
     have qq645 := @Cash.Proof.aLeaf ℝ qq4 qq119 (⟨0, 8208, 0⟩) (⟨0, 256, 0⟩) (⟨0, 8464, 0⟩) rfl
     let qq646 := Cash.Proof.leaf ⟨0, 8464, 0⟩ qq119
     have qq647 := Cash.Proof.left0 _ _ _ _ _ qq645 (@Cash.Proof.aj ℝ qq4 qq646 qq492)
     let qq648 := Cash.Proof.node qq646 qq492
     let qq649 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ qq328) qq641
     have qq650 := Cash.Proof.right0 _ _ _ _ _ qq647 (@Cash.Proof.aj ℝ qq4 qq648 qq649)
     let qq651 := Cash.Proof.node qq648 qq649
     have qq652 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 427504694996232486039, 44642499⟩ Cash.Proof.eps) qq651
     let qq653 := Cash.Proof.node (Cash.Proof.node qq607 qq273) qq642
     have qq654 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 427504694996232486039, 44642499⟩ Cash.Proof.eps) qq651) (Cash.Proof.node qq570 qq653)
     have qq655 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq650 qq652) (@Cash.Proof.aj ℝ qq4 qq570 qq653) qq654
     have qq657 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨427504694996232486039, 0, 44642499⟩) (⟨0, 427504694996232486039, 44642499⟩) rfl
     have qq658 := Cash.Proof.left0 _ _ _ _ _ qq657 (@Cash.Proof.azl ℝ qq4 qq9)
     have qq659 := @Cash.Proof.cLeaf ℝ qq4 qq119 (⟨8464, 0, 0⟩) (⟨0, 8464, 0⟩) rfl
     have qq660 := @Cash.Proof.cLeaf ℝ qq4 qq281 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
     have qq661 := @Cash.Proof.left1 ℝ _ qq12 qq296 qq492 Cash.Proof.z qq12 qq660 (@Cash.Proof.azr ℝ qq4 qq12)
     have qq662 := @Cash.Proof.both ℝ _ qq422 qq300 qq646 qq492 Cash.Proof.z qq12 qq12 qq659 qq661 (@Cash.Proof.azl ℝ qq4 qq12)
     have qq663 := @Cash.Proof.cLeaf ℝ qq4 qq328 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
     have qq664 := @Cash.Proof.cLeaf ℝ qq4 qq396 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
     have qq665 := @Cash.Proof.both ℝ _ qq349 qq402 (Cash.Proof.leaf ⟨0, 512, 0⟩ qq328) qq641 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq663 qq664 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq666 := Cash.Proof.both _ _ _ _ _ _ _ qq662 qq665 (@Cash.Proof.azr ℝ qq4 qq12)
     have qq667 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨427504694996232486039, 0, 44642499⟩ Cash.Proof.eps) qq9) (Cash.Proof.node qq424 (Cash.Proof.node qq349 qq402)) (Cash.Proof.leaf
       ⟨0, 427504694996232486039, 44642499⟩ Cash.Proof.eps) qq651 qq9 qq12 (Cash.Proof.node qq9 qq12) qq658 qq666 (@Cash.Proof.aj ℝ qq4 qq9 qq12)
     have qq668 := @Cash.Proof.cLeaf ℝ qq4 qq393 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
     have qq669 := @Cash.Proof.cLeaf ℝ qq4 qq251 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
     have qq670 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 246703559082660000, 17856⟩) (⟨246703559082660000, 0, 17856⟩) rfl
     have qq671 := @Cash.Proof.both ℝ _ qq261 (Cash.Proof.leaf ⟨0, 246703559082660000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq518 (Cash.Proof.leaf ⟨246703559082660000, 0, 17856⟩
       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq669 qq670 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq672 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
     have qq673 := Cash.Proof.both _ _ _ _ _ _ _ qq671 qq672 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq674 := Cash.Proof.both _ _ _ _ _ _ _ qq668 qq673 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq675 := @Cash.Proof.cLeaf ℝ qq4 qq355 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
     have qq676 := @Cash.Proof.both ℝ _ qq363 qq269 qq607 qq273 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq675 qq272 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq677 := @Cash.Proof.cLeaf ℝ qq4 qq367 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
     have qq678 := @Cash.Proof.both ℝ _ qq429 qq389 (Cash.Proof.node qq607 qq273) qq642 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq676 qq677 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq679 := Cash.Proof.both _ _ _ _ _ _ _ qq674 qq678 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
     have qq680 := Cash.Proof.both _ _ _ _ _ _ _ qq667 qq679 (@Cash.Proof.azr ℝ _ _)
     have qq683 := fun (qq1 : ¬qq2 ≤ 1) => have qq613 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) qq109)
       (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.negLE _ _ _ qq1) :); have qq620 := (Cash.L.negD _ _ 2 qq619 (Cash.L.negD _ _ 1 qq617 (Cash.L.packD _ _ qq613)) :); have qq625 := (fun (qq612 : Cash.L.D qq273 6) =>
       Cash.L.OrderBox.conflict _ _ _ _ _ _ qq621 (@Cash.L.linkOne ℝ qq4 Cash.L.Rules.realLaw) qq623 (@Cash.Proof.azr ℝ qq4 qq273) _ 1 1 _ (@Cash.L.topD ℝ qq4 qq622) qq96 qq620 qq612 (@Eq.refl Bool true) :);
       have qq626 := (@Cash.L.unpackD ℝ qq4 qq273 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq625) :); have qq627 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq611 qq626 (@Cash.Proof.left1 ℝ _ _ qq607 qq273 _ _
       (@Cash.Proof.aj ℝ _ qq607 qq273) (@Cash.Proof.aj ℝ _ _ _)) :); have qq644 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq627 (Cash.Proof.heqMul _ _ _ qq638 qq643) (@Cash.Proof.both ℝ _ _ _ qq641 qq642 _ _ _
       (@Cash.Proof.left1 ℝ _ _ _ qq641 _ _ (@Cash.Proof.aj ℝ _ _ qq641) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq642) (@Cash.Proof.aj ℝ _ _ _)) :);
       have qq656 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq573 qq644 qq655 :); have qq681 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq458 qq656 qq680 :);
       have qq682 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq182 qq681 (@Cash.Proof.both ℝ _ _ qq181 qq9 qq12 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq8 _ _ (@Eq.refl Bool true)) qq264 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :);
       (Cash.Proof.hfalse qq682 :)
     exact Classical.byContradiction qq683)

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
