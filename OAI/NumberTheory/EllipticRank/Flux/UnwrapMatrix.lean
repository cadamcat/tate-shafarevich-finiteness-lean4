-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Flux.Unwrap

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

namespace Band
variable {d} (b : d.Band)

theorem high (z : Input) [Regime z] : compileScale ≤ z.G := by (set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1
                                                                have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 5) (Tropic.Step.one q4)) (@Iff.refl _) q2
                                                                have q6 := Tropic.Step.cmp_link q4 (Scale.v compileScale) (Ej 5) (Tropic.Step.one q4) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                                have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 50) }) 0
                                                                  (Tropic.Step.one q4) 5 rfl rfl
                                                                have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 50) }) 1
                                                                  (Scale.v compileScale) 5 rfl rfl
                                                                have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v z.G) (Ej 5))
                                                                have q12 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 50) })
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
                                                                have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 50 rfl)
                                                                have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 5) (Ej 50) (Tropic.Step.one q4)) (@Iff.refl _) q14
                                                                have q16 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q7 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.leftMark q4 _ _ _ q10)
                                                                have q17 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 50) }) 2
                                                                  (Ej 50) 5 rfl rfl
                                                                have q18 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v compileScale) fun h => Ej 50) })
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 2))))) 5 rfl rfl
                                                                have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q17 q15 q6 _ q16 q18
                                                                have q21 := fun (q1 : ¬compileScale ≤ z.G) => have q9 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Scale.v compileScale) (Tropic.Step.one q4) q1 :);
                                                                  have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q7 (And.left (EjS_cmp 5)) q9 (Tropic.Mag.rightMark _ _ _ _ q10) :);
                                                                  have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q11 q12 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q19) :)
                                                                exact Classical.byContradiction q21)

variable [compileScale.Small I] [compileScale.Small J]
variable (f : compileScale.MatZ J I)

local notation "run" => Hom.actZ (high z)

private theorem natural_proj :
    (b.boxProj J).comp (run _ f) = (run _ f).comp (b.boxProj I) :=
  Hom.actZ_natural ..

private theorem natural_incl :
    (b.boxIncl J).comp (run _ f) =
    ((run p.V f).prod (run p.V f)).comp (b.boxIncl I) := by
  rw [boxIncl,Hom.comp_assoc,Hom.actZ_natural,boxIncl]
  apply Hom.ext
  intro
  simp only [Hom.comp_apply,prodPow, Hom.pair_apply, Hom.prod_apply, El.fst_pair, El.snd_pair]
  rw [← Hom.comp_apply ((Hom.fst _ _).pow _), ← Hom.comp_apply ((Hom.snd _ _).pow _),
    Hom.actZ_natural,Hom.actZ_natural]
  simp only [Hom.comp_apply]

variable {b} {x : (p.V.pow I).Sector} {y : (p.V.pow J).Sector}
    {U : (b.tray.pow I).Sub} {V : (b.tray.pow J).Sub}

/-- Integer matrix operation through the presentation,
  by naturality. -/
theorem Codes.image (c : b.Codes U x) :
    b.Codes ((run _ f).image U) (x.image (run p.V f) ⊔ b.s.pow J) := by
  unfold Codes at *
  rw [Sector.envelope_sup,Sector.envelope_image, ← c, ← b.reveal_bot]
  exact Viewlift.up_image b.epi_proj (b.natural_incl f) (b.natural_proj f) _

/-- Integer matrix operation through the presentation,
  by naturality. -/
theorem Codes.preimage (c : b.Codes V y) :
    b.Codes ((run _ f).preimage V) (b.n.pow I ⊓ y.preimage (run p.V f)) := by
  rw [Codes,Sector.envelope_inf,Sector.envelope_preimage, ← c, ← b.reveal_top]
  exact Viewlift.up_preimage b.inj_incl (b.natural_incl f) (b.natural_proj f) _

/-- Integer matrix operation through the presentation,
  by naturality. -/
theorem Codes.ker (c : b.Codes U x) :
    b.Codes (U ⊓ (run _ f).ker) (x ⊓ (b.s.pow J).preimage (run p.V f)) := by
  have g := c.inf (b.codes_bot.preimage f)
  rwa [← inf_assoc,inf_eq_left.mpr ((c.le_iff b.codes_top).mp le_top)] at g

theorem Valid.image (c : b.Valid U) : b.Valid ((run _ f).image U) :=
  have k := c.1.image f
  k.valid (k.of_crisp ((b.splice (Moves.actZ p.base (high z) f)).crisp
    c.2.2.2 b.tight_s.2.2).2)

theorem Valid.preimage (c : b.Valid V) : b.Valid ((run _ f).preimage V) :=
  have k := c.1.preimage f
  k.valid (k.of_crisp ((b.splice (Moves.actZ p.base (high z) f)).crisp
    b.tight_n.2.2 c.2.2.2).1)

/-- Length formula via exchange: splice toward the south pair. -/
theorem Valid.split (c : b.Valid U) :
    b.length (b.release (U ⊓ (run _ f).ker)) + b.length (b.release ((run _ f).image U)) =
      b.length (b.release U) := by
  have ker := c.1.ker f
  have im := c.1.image f
  have e := b.splice (x := b.release U) (y := b.s.pow J) (Moves.actZ p.base (high z) f)
  obtain ⟨a,g⟩ := e.crisp c.2.2.2 b.tight_s.2.2
  rw [ker.release,im.release,e.add c.2 b.tight_s (ker.of_crisp a) (im.of_crisp g),
    length_s,add_zero]
