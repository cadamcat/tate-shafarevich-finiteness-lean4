-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: replaced old Twin bridge with double-hull analog of Vessel.Carry -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Prepaid
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Curtain
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Lift

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX Params

namespace Boat
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {A B : z.localMat p} {r : z.Pen p}

/-- Like carry; now for the double hull. -/
def carry₂ (s p) (A : z.localMat p) :=
  z.sail₂ s s p (z.poem s A)

set_option maxRecDepth 100000 in
theorem legal_carry₂ : Legal z.carry₂ := by unfold carry₂; (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1 qi2
                                                                     let q6 := internalSpace Dyn
                                                                     let q14 := z.toParams
                                                                     let q26 := fun (ρ : PUnit.{1}) => StationField
                                                                     let q29 := q14.toSettings
                                                                     let q34 := fun (ρ : (_ : (_ : (_ : Sigma q26) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2
                                                                     let q42 := (Chassis.H z.toChassis).zoneSpace
                                                                     let q45 := Space.hom q6 q42
                                                                     exact fun (q1 : Probe) => have q47 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : NSA.Plot q4) => have q44 := (fun
                                                                       (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : NSA.Plot q9) => have q41 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                       (Arr q11.obj q7.obj)) (q13 : (j : NSA.Obj.El q11.obj) → NSA.Obj.El (localMat q14 (q9 (ieval q12 j)))) (q15 : NSA.Plot q13) => have q16 := (Plot.app
                                                                       (@legal_ieval_const q11.obj q7.obj q12 q11) (plot_id q11) :); have q17 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q11) q16 :); have q18 := (Plot.app
                                                                       (@legal_sail₂ qi1 _ qi2 q11) (Plot.app (Plot.asLegal q5 q11) q17) :); have q19 := (Plot.app q18 (Plot.app (Plot.asLegal q5 q11) q17) :); have q20 := (Plot.app q19
                                                                       (Plot.app (Plot.asLegal q10 q11) q16) :); have q23 := (fun (q21 : NSA.Obj.El q11.obj) => @poem._proof_3 qi1 q14 (q9 (ieval q12 q21)) (q4 (ieval q8 (ieval q12 q21)))
                                                                       (q13 q21) :); have q25 := (fun (q24 : NSA.Obj.El q11.obj) => Note._proof_3 q14 :); have q27 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q26))))
                                                                       (Transfer.Prog.push PUnit.{1} q26 (fixed StationField) Transfer.Prog.empty q14.k) q11 :); have q28 := (Transfer.Prog.plot_push _ (fun ρ => Nat.Primes) q27 (Plot.app
                                                                       (Plot.asLegal q10 q11) q16) :); have q30 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℕ)) q29.n q11 :); have q31 := (@legal_auto _ _ _ (instAllLegalEl
                                                                       (fixed ℝ)) q29.bar q11 :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q28 q30) q31 :); have q33 := (@legal_auto _ _ _
                                                                       (@instAllLegalEl _) (maps q14) q11 :); have q35 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard Type)) q29.L q11 :); have q36 := (Transfer.Prog.plot_push _
                                                                       (fun ρ => Type) (Transfer.Prog.plot_push _ q34 q32 q33) q35 :); have q37 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite ρ.2) _ _ q25 q36 :);
                                                                       have q38 := (Transfer.Prog.plot_push _ (fun ρ => Stamp) q37 (Plot.app (Plot.asLegal q5 q11) q17) :); have q39 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                       FinEmb ρ.1.1.1.1.1.1.1.2.K ρ.1.1.1.1.1.1.2 → Gal(ρ.1.1.1.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.1.1.1.1.1.1.2.K) q38 q15 :); (@Plot.app _ _ _ _ _ _ _ _ q20
                                                                       (fun i => poem q14 (q4 (ieval q8 (ieval q12 i))) (q13 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q39) :) :); (@plot_fun q7 (fun i => NSA.Obj.El (localMat q14 (q9 i)))
                                                                       (fun i x => Hom (Stage.obj (hull₂ z (q4 (ieval q8 i)) (q9 i))) (Stage.obj (hull₂ z (q4 (ieval q8 i)) (q9 i)))) q6 q42 (fun i => instLawElInternalSpaceDyn (localMat q14
                                                                       (q9 i))) (fun i x => Hom.instLawZoneSpace) (fun i A => sail₂ z (q4 (ieval q8 i)) (q4 (ieval q8 i)) (q9 i) (poem q14 (q4 (ieval q8 i)) A)) q41 :) :); (@plot_fun q2
                                                                       (fun i => HPrime) (fun i x => NSA.Obj.El (localMat q14 x) → Hom (Stage.obj (hull₂ z (q4 i) x)) (Stage.obj (hull₂ z (q4 i) x))) q6 q45 (fun i =>
                                                                       instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p A => sail₂ z (q4 i) (q4 i) p (poem q14 (q4 i) A)) q44 :) :);
                                                                       (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → NSA.Obj.El (localMat q14 p) → Hom (Stage.obj (hull₂ z x p)) (Stage.obj (hull₂ z x p))) q6 (Space.hom q6 q45)
                                                                          (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p A => sail₂ z s s p (poem q14 s A)) q47 :))

variable (hp : z.Has p) (hs : z.Live s)
include hp hs

lemma twin_note (n : z.Note s r A) (h : r.Sends (z.plain s) (z.plain s)) :
    z.Cruise₂ (z.carry₂ s p A) r := by
  have e := (z.note_poem s A).agree n
  refine (z.plot_sail₂ hp hs hs ?_).congr ((e _).to (z.ghost_for ..))
  intro c x m
  have := (((e _).to (z.ghost_le ..)) m).add (h m)
  rwa [Rod.sub_hit,sub_add_cancel] at this

lemma twin_visa (h : z.Visa s .canon .canon A) (n : z.Note s r A) :
    z.Cruise₂ (z.carry₂ s p A) r :=
  z.twin_note hp hs n (h.sends n)

lemma twin_poem (h : z.Visa s .canon .canon A) :
    z.Cruise₂ (z.carry₂ s p A) (z.poem s A) :=
  z.twin_visa hp hs h (z.note_poem s A)

lemma carry₂_one : z.carry₂ s p 1 = Hom.id _ :=
  (z.twin_note hp hs (z.note_one s) (Rod.sends_one.mpr le_rfl)).eq
    (z.model_hull₂ hp hs).idPlot rfl

lemma carry₂_add (h : z.Visa s .canon .canon A) (k : z.Visa s .canon .canon B) :
    z.carry₂ s p (A+B) = z.carry₂ s p A + z.carry₂ s p B :=
  (z.twin_visa hp hs (h.add k) ((z.note_poem s A).add (z.note_poem s B))).eq
    ((z.twin_poem hp hs h).add (z.twin_poem hp hs k)) rfl

lemma carry₂_mul (h : z.Visa s .canon .canon A) (k : z.Visa s .canon .canon B) :
    z.carry₂ s p (A*B) = (z.carry₂ s p A).comp (z.carry₂ s p B) :=
  (z.twin_visa hp hs (h.mul k) ((z.note_poem s A).mul (z.note_poem s B))).eq
    ((z.twin_poem hp hs h).comp (z.twin_poem hp hs k)) rfl

lemma clipHull_carry₂ (l : t ≤ s) (h : z.Visa s .canon .canon A) :
    (z.clipHull₂ s t p).comp (z.carry₂ s p A) =
      (z.carry₂ t p A).comp (z.clipHull₂ s t p) :=
  ((z.plot_clipHull₂ hp hs l).comp (z.twin_poem hp hs h)).eq
    ((z.twin_visa hp (hs.mono l) (h.mono l) ((z.note_poem s A).mono l)).comp
      (z.plot_clipHull₂ hp hs l)) (by simp)

lemma carry₂_mask (U) (f : IPred (z.k.fin p)) :
    (z.carry₂ s p (z.mask f)).image U ≤ U := by
  have h := z.twin_note hp hs (z.note_mask f s) (z.prune_sends ..)
  exact h.paints.prunes h.source U

lemma carry₂_ver {M} (ok : z.OK M) :
    z.carry₂ s p (z.vertical p M) = z.upright₂ s p M :=
  (z.twin_note hp hs (z.note_nib ..) (z.nib_berth ok ..)).eq
    (z.cruise_upright₂ hp hs ok) rfl

lemma carry_drain {q a b} (hq : z.Seat q) (ha : z.Valid a) (hb : z.Valid b)
    (h : z.Visa s .canon .canon A) (k : z.Visa s a b A) :
    Mounts (z.carry₂ s p A) (z.carry s p a b A) (z.drain s p q a) (z.drain s p q b) :=
  z.drain_mount hp hs hq ha hb hs (z.twin_poem hp hs h) (z.cruise_poem hp hs ha hb k)

end Boat
end OAI.NumberTheory.RankCircuits.Square
