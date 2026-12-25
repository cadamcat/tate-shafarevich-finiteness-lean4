-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Humming
public import OAI.NumberTheory.EllipticRank.Ambient.Marina.DialPrice
public import OAI.NumberTheory.EllipticRank.FQ.Commands
public import OAI.NumberTheory.EllipticRank.QBar.Reduction

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run) {R S : z.feed.sig.Wire}

abbrev Both := z.feed.prodVoice (a := R) (b := S)
abbrev Call := z.feed.Cmd (a := R)
abbrev Valid := @FQ.Input.Valid z.feed R
abbrev Clear := @FQ.Input.Clear z.feed R

/-- Ready horn on a feed. -/
structure Cued (x : z.Pool R) (r : z.Horn R) : Prop extends z.Feed x where
  listen : z.feed.Clear x r

variable {r : z.Horn R}

abbrev flood (p : HPrime) (x : z.Pool R) := z.base.red₂ p (z.rc x)
abbrev mute (p : HPrime) (x : z.Pool R) (t : z.Call r) : z.H.Zone R :=
  z.press.mute (z.label z.v p) x t

set_option maxHeartbeats 4000000 in
def meter (p : HPrime) (x : z.Pool R) (t : z.Call r) : ℝˢ :=
  Transfer.Prog.read ((ρ : (_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) × Voice
    (delta% (delta% ρ.1).2)) × Nat.Primes) × Frame.Cmd (Production.frame (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% ρ.1).2)) (fun ρ => ℝ) (fun ρ => Production.fee
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
    (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) × Voice (delta% (delta% ρ.1).2)) × Nat.Primes) (fun ρ => Frame.Cmd (Production.frame
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% ρ.1).2)) (Call z r) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame
    (delta% (delta% ρ.1).2)).C (delta% ρ.2)) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame
    (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Horn z R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Bundle (Production.frame
    (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (Pool z R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
    (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% R.1)) x) r) p) t) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q4 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
       let q11 := Input.shapes (feed z)
       have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
         (@Transfer.Prog.models_empty q1) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
         have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q6 :); have q49 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run i))).g) (q10 : Rep q8.stage R.val q9) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ R.val _ q9 q12 q10 :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q13 :); have q48 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q8.run (q15.run i)))).C (q9 (q15.run i)))
         (q17 : Rep q15.stage x q16) => have q20 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (@Rep.reidx _ _ _ _ _
         (@Rep.reidx q1 _ _ _ q2 q3 q8) q15)) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q20 :);
         have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ R.val _ (fun i => q9 (q15.run i)) q21 (@Rep.reidx _ q11 _ R.val q9 q10 q15) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q22 :);
         have q46 := (fun (q18 : ShelfModel.Sample → Nat.Primes) (q19 : Rep q15.stage p q18) => have q45 := (fun (q24 : Reidx q15.stage) (q25 : (i : ShelfModel.Sample) → Voice (q9 (q15.run (q24.run i)))) (q26 : Rep q24.stage r q25) =>
         have q27 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((Playhouse.showing z.toPlayhouse z.v).p) _ (fun i => q2 (q8.run (q15.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx
         (Rep.reidx (Rep.reidx q3 q8) q15) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run (q15.run (q24.run i)))))
         (@Transfer.Prog.models_empty q24.stage) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q27) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ R.val _ (fun i => q9 (q15.run (q24.run i))) q28
         (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val q9 q10 q15) q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices (feed z) R) _ r _ q25 q29 q26 :); have q31 := (Transfer.Prog.rep_readType _
         (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q30 :); have q44 := (fun (q32 : Reidx q24.stage) (q33 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (q2 (q8.run (q15.run (q24.run (q32.run i)))))) (q25 (q32.run i)))
         (q34 : Rep q32.stage t q33) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q15) q24) q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q8.run (q15.run
         (q24.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Rep.reidx (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val q9 q10 q15) q24) q32 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape
         (Production.frame ρ.2).g) q11 _ R.val _ (fun i => q9 (q15.run (q24.run (q32.run i)))) q36 q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z R) _ x _ (fun i => q16 (q24.run
         (q32.run i))) q38 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q16 q17 q24) q32) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z R) _ r _ (fun i => q25 (q32.run i)) q39 (Rep.reidx q26 q32) :);
         have q41 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q18 (q24.run (q32.run i))) q40 (Rep.reidx (Rep.reidx q19 q24) q32) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd
         (Production.frame ρ.1.1.1.1.2) ρ.1.2) (Call z r) _ t _ q33 q41 q34 :); have q43 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Production.fee ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) _ (fixed ℝ) _ q42
         (@Transfer.tr_std q32.stage Type ℝ) :); (Transfer.doneBase q32.stage _ q43 :) :); (Transfer.discharge _ _ (Call z r) _ _ q31 q44 :) :); (Transfer.discharge _ _ (Horn z R) _ _ q23 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q15.stage Type Nat.Primes) q46 :) :); (Transfer.discharge _ _ (Pool z R) _ _ q14 q48 :) :); (Transfer.discharge _ _ q11 _ _ q7 q49 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q50 :)
       exact Transfer.doneClose _ _ q52))

def Bonus (p : HPrime) (x : z.Pool R) (t u : z.Call r) : Prop :=
  Transfer.Prog.readProp ((ρ : (ρ : (_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Voice (delta% ρ.2)) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C
    (delta% (delta% ρ.1).2)) × Nat.Primes) × Frame.Cmd (Production.frame (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) × Frame.Cmd (Production.frame
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Production.Bonus (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame
    (delta% ρ.2)).g) × Voice (delta% ρ.2)) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) × Nat.Primes) × Frame.Cmd (Production.frame (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))
    (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Frame.Cmd (Production.frame (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Call z r) (Transfer.Prog.push
    ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Voice (delta% ρ.2)) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) × Nat.Primes) (fun ρ =>
    Frame.Cmd (Production.frame (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (Call z r) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame
    (delta% ρ.2)).g) × Voice (delta% ρ.2)) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
    (Production.frame (delta% ρ.2)).g) × Voice (delta% ρ.2)) (fun ρ => Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) (Pool z R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape
    (Production.frame (delta% ρ.2)).g) (fun ρ => Voice (delta% ρ.2)) (Horn z R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% R.1)) r) x) p) t) u)

variable {x : z.Pool R} {t u : z.Call r}

lemma mute_le (p) (h : z.Cued x r) (ht : z.Valid t) :
    z.mute p x t ≤ z.flood p x :=
  z.press.mute_le _ h.listen ht

lemma mute_add (p) (h : z.Cued x r) (ht : z.Valid t) (hu : z.Valid u) :
    z.mute p x (t+u) = z.mute p x t ⊓ z.mute p x u :=
  z.press.mute_add _ h.listen ht hu

lemma mute_tap (p) (h : z.Cued x r) (f : z.Via R S) :
    z.mute p x (z.feed.tap r f) = (z.flood p x).ker f :=
  z.press.mute_tap _ h.listen f

lemma flood_combine {y : z.Pool S} (p) (h : z.Feed x) (g : z.Feed y) :
    z.flood p (z.combine x y) = (z.flood p x).prod (z.flood p y) := by
  rw [flood,z.rc_combine h g]
  exact z.base.Q.red_prod ..

lemma Cued.combine {z : Run} {R S} {x : z.Pool R} {r} {y : z.Pool S} {s}
    (h : z.Cued x r) (g : z.Cued y s) : z.Cued (z.combine x y) (z.Both r s) :=
  ⟨h.toFeed.combine g.toFeed, z.press.clear_prod h.listen g.listen⟩

variable {p : HPrime}

set_option maxHeartbeats 4000000 in
/-- Main grouped price identity. -/
lemma muted_meter (hp : z.cfg.Has p) (h : z.Cued x r) (ht : z.Valid t) :
    ((z.flood p x).dim - (z.mute p x t).dim).val =ₐ[z.G.v] z.meter p x t := by
  refine (z.press.mute_price ((z.label_mem _ _).mp hp) h.listen ht).symm.trans ?_
  refine z.listen _ (z.feed.meter_bounded _ _ _) ?_
  have b := h.toFeed.plain
  (suffices q0 : ∀ (P : Production) {p : Nat.Primes}, p ∈ P.primes → ∀ (capture : Shape
     (Production.frame P).g) {x : Bundle (Production.frame P).C capture}, Production.Plain P x → ∀ {r : Voice capture} {t : Frame.Cmd (Production.frame P) r} (w : Oracle.World), Frame.Good (Production.frame P) w → Frame.meter
     (Production.frame P) p x t w = Production.fee P x p t from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := z.p
      let q20 := (Playhouse.showing z.toPlayhouse z.v).p
      let q23 := fixed Frame
      let q29 := Input.shapes (feed z)
      let q67 := Playhouse.input z.toPlayhouse z.v
      let q68 := Playhouse.label z.toPlayhouse z.v p
      let q69 := Input.meter q67 q68 x t
      have q138 := fun (q88 : ShelfModel.Stage) => have q136 := (fun (q89 : ShelfModel.Sample → Production) (q90 : Rep q88 q5 q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q20 _ q89
        (@Transfer.Prog.models_empty q88) q90 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q20) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Frame) q23 _ ((feed z).f) _ (fun i => Production.frame
        (q89 i)) (@Transfer.Prog.models_empty q88) q92 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q93 :); have q135 := (fun (q95 : Reidx q88) (q96 : (i : ShelfModel.Sample) → Shape (Production.frame (q89
        (q95.run i))).g) (q97 : Rep q95.stage R.val q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Frame) q23 _ ((feed z).f) _ (fun i => Production.frame (q89 (q95.run i))) (@Transfer.Prog.models_empty q95.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q23 (frameOf._proof_1 q20) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q20 _ _ (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx q88 q4 _ _ q89 q90 q95))) :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q29 _ R.val _ q96 q98 q97 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q99 :); have q134 := (fun (q101 : Reidx q95.stage)
        (q102 : (i : ShelfModel.Sample) → Bundle (Production.frame (q89 (q95.run (q101.run i)))).C (q96 (q101.run i))) (q103 : Rep q101.stage x q102) => have q106 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q20 _ (fun i =>
        q89 (q95.run (q101.run i))) (@Transfer.Prog.models_empty q101.stage) (Rep.reidx (Rep.reidx q90 q95) q101) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q20) _ q106 :); have q108 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q23 _ ((feed z).f) _ (fun i => Production.frame (q89 (q95.run (q101.run i)))) (@Transfer.Prog.models_empty q101.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q29 _ R.val _
        (fun i => q96 (q101.run i)) q108 (@Rep.reidx _ q29 _ R.val q96 q97 q101) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q109 :); have q132 := (fun (q104 : ShelfModel.Sample → Nat.Primes)
        (q105 : Rep q101.stage p q104) => have q131 := (fun (q111 : Reidx q101.stage) (q112 : (i : ShelfModel.Sample) → Voice (q96 (q101.run (q111.run i)))) (q113 : Rep q111.stage r q112) => have q114 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q23 _ ((feed z).f) _ (fun i => Production.frame (q89 (q95.run (q101.run (q111.run i))))) (@Transfer.Prog.models_empty q111.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q23 (frameOf._proof_1 q20) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q20 _ _ (@Transfer.Prog.models_empty q111.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q90 q95) q101) q111))) :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q29 _ R.val _ (fun i => q96 (q101.run (q111.run i))) q114 (@Rep.reidx _ q29 _ R.val _ (@Rep.reidx _ q29 _ R.val q96 q97 q101) q111) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices
        (feed z) R) _ r _ q112 q115 q113 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q116 :); have q121 := (Rep.reidx (Rep.reidx (Rep.reidx q90 q95) q101) q111 :); have q130 := (fun
        (q118 : Reidx q111.stage) (q119 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (q89 (q95.run (q101.run (q111.run (q118.run i)))))) (q112 (q118.run i))) (q120 : Rep q118.stage t q119) =>
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q89 (q95.run (q101.run (q111.run (q118.run i))))) (@Transfer.Prog.models_empty q118.stage) (Rep.reidx q121 q118) :); have q123 := (Rep.reidx
        (@Rep.reidx _ q29 _ R.val _ (@Rep.reidx _ q29 _ R.val q96 q97 q101) q111) q118 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q29 _ R.val _ (fun i => q96 (q101.run (q111.run
        (q118.run i)))) q122 q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z R) _ x _ (fun i => q102 (q111.run (q118.run i))) q124 (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q102 q103 q111) q118) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z R) _ r _ (fun i => q112 (q118.run i)) q125 (Rep.reidx q113 q118) :); have q127 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q104 (q111.run (q118.run i))) q126 (Rep.reidx (Rep.reidx q105 q111) q118) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.2) ρ.1.2)
        (Call z r) _ t _ q119 q127 q120 :); have q129 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Production.fee ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) _ (fixed ℝ) _ q128 (@Transfer.tr_std q118.stage Type ℝ) :);
        (Transfer.doneBase q118.stage _ q129 :) :); (Transfer.discharge _ _ (Call z r) _ _ q117 q130 :) :); (Transfer.discharge _ _ (Horn z R) _ _ q110 q131 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q101.stage Type Nat.Primes) q132 :) :); (Transfer.discharge _ _ (Pool z R) _ _ q100 q134 :) :); (Transfer.discharge _ _ q29 _ _ q94 q135 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q88 (Type 2) Production) q136 :)
      have q167 := fun (q1 : ShelfModel.Stage) => have q165 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5 q2) => have q163 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage Type Nat.Primes) :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q5) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf q5) _ (fun i => (q2 (q6.run i)).toScenery) (@Transfer.Prog.models_empty q6.stage) q12 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 (sceneOf q5)) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ ((cfg z).primes) _ (fun i => (q2
        (q6.run i)).primes) q10 q14 :); have q161 := (fun (q8 : ShelfModel.Sample → Nat.Primes) (q9 : Rep q6.stage p q8) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q8 q15 q9 :);
        have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q16 :); have q160 := (fun (q18 : Reidx q6.stage) (q19 : ∀ (i : ShelfModel.Sample), q8 (q18.run i) ∈ (q2 (q6.run (q18.run i))).primes) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q20 _ (fun i => q2 (q6.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q3 q6) q18) :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q20) _ q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) q23 _ ((feed z).f) _ (fun i => Production.frame (q2 (q6.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) q22 :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q24 :); have q159 := (fun (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q6.run (q18.run (q26.run i))))).g)
        (q28 : Rep q26.stage R.val q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) q23 _ ((feed z).f) _ (fun i => Production.frame (q2 (q6.run (q18.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q23 (frameOf._proof_1 q20) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q20 _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q6) q18) q26))) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q29 _ R.val _ q27 q30 q28 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q31 :); have q158 := (fun (q33 : Reidx q26.stage)
        (q34 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q6.run (q18.run (q26.run (q33.run i)))))).C (q27 (q33.run i))) (q35 : Rep q33.stage x q34) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q6) q18) q26) q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q6.run (q18.run (q26.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q36 :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q29 _ R.val _ (fun i => q27 (q33.run i)) q37 (Rep.reidx q28 q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.2).C ρ.2) (Pool z R) _ x _ q34 q38 q35 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Plain ρ.1.1.2 ρ.2) _ _ q39 :); have q157 := (fun (q41 : Reidx q33.stage)
        (q42 : ∀ (i : ShelfModel.Sample), Production.Plain (q2 (q6.run (q18.run (q26.run (q33.run (q41.run i)))))) (q34 (q41.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) q23 _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q6.run (q18.run (q26.run (q33.run (q41.run i))))))) (@Transfer.Prog.models_empty q41.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q23 (frameOf._proof_1 q20) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q20 _ _ (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ q4 _ _ _ q36 q41))) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q29 _ R.val _ (fun i => q27 (q33.run (q41.run i))) q43
        (@Rep.reidx _ q29 _ R.val _ (Rep.reidx q28 q33) q41) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q44 :); have q73 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q18) q26) q33) q41 :); have q156 := (fun
        (q46 : Reidx q41.stage) (q47 : (i : ShelfModel.Sample) → Voice (q27 (q33.run (q41.run (q46.run i))))) (q48 : Rep q46.stage r q47) => have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q20) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q20 _ _ (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q36 q41) q46)) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Frame) q23 _
        ((feed z).f) _ (fun i => Production.frame (q2 (q6.run (q18.run (q26.run (q33.run (q41.run (q46.run i)))))))) (@Transfer.Prog.models_empty q46.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q29 _ R.val _ (fun i => q27 (q33.run (q41.run (q46.run i)))) q50 (@Rep.reidx _ q29 _ R.val _ (@Rep.reidx _ q29 _ R.val _ (Rep.reidx q28 q33) q41) q46) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2)
        (Input.Voices (feed z) R) _ r _ q47 q51 q48 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q52 :); have q155 := (fun (q54 : Reidx q46.stage) (q55 : (i : ShelfModel.Sample) → Frame.Cmd
        (Production.frame (q2 (q6.run (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run i))))))))) (q47 (q54.run i))) (q56 : Rep q54.stage t q55) => have q148 := (fun (q57 : NSA.Obj.El Oracle.Worlds) (q58 : Reidx q54.stage)
        (q59 : ShelfModel.Sample → Oracle.World) (q60 : Rep q58.stage q57 q59) => have q61 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q36 q41) q46) q54) q58 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q20 _ (fun i => q2 (q6.run (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run (q58.run i))))))))) (@Transfer.Prog.models_empty q58.stage) q61 :);
        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q20) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Frame) q23 _ ((feed z).f) _ (fun i => Production.frame (q2 (q6.run (q18.run (q26.run (q33.run (q41.run
        (q46.run (q54.run (q58.run i)))))))))) (@Transfer.Prog.models_empty q58.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q57 _ q59 q64 q60 :); have q66 := (Transfer.Prog.tr_readProp _
        (fun ρ => Frame.Good ρ.1.2 ρ.2) _ _ q65 :); have q70 := (Rep.reidx (@Rep.reidx _ q29 _ R.val _ (@Rep.reidx _ q29 _ R.val _ (@Rep.reidx _ q29 _ R.val _ (Rep.reidx q28 q33) q41) q46) q54) q58 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Frame) q23 _ q67.f _ (fun i => Production.frame (q2 (q6.run (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run (q58.run i))))))))))
        (@Transfer.Prog.models_empty q58.stage) q63 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes q67) _ R.val _ (fun i => q27 (q33.run (q41.run (q46.run (q54.run (q58.run i)))))) q71 q70 :);
        have q74 := (Rep.reidx (Rep.reidx (Rep.reidx q73 q46) q54) q58 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q8 (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run (q58.run i))))))))
        (@Transfer.Prog.models_empty q58.stage) q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.label._proof_1 z.toPlayhouse z.v p) _ q75 :); have q77 := (@Transfer.Prog.models_push q58.stage
        ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => ρ.1.2.Label) (Input.P q67) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes q67) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q23 Transfer.Prog.empty q67.f) R.val) q68 (fun i => ⟨⟨PUnit.unit, Production.frame (q2 (q6.run (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run (q58.run i)))))))))⟩, q27 (q33.run (q41.run (q46.run (q54.run
        (q58.run i)))))⟩) (fun i => q8 (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run (q58.run i)))))))) q72 q76 :); have q78 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q34 q35 q41) q46) q54) q58 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore q67 R) _ x _ (fun i => q34 (q41.run (q46.run (q54.run (q58.run i))))) q77 q78 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) (Input.Voices q67 R) _ r _ (fun i => q47 (q54.run (q58.run i))) q79 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q47 q48 q54) q58) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) (Input.Cmd q67 r) _ t _ (fun i => q55 (q58.run i)) q80 (@Rep.reidx _ _ _ t q55 q56 q58) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Input.meter._proof_1 q67 R r q68 x t) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q58.stage)
        (@Transfer.tr_std q58.stage Type Oracle.World) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q83 (@Transfer.tr_std q58.stage Type ℝ) :);
        have q85 := (@Transfer.Prog.models_push q58.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) q69 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i => Frame.meter (Production.frame (q2 (q6.run (q18.run
        (q26.run (q33.run (q41.run (q46.run (q54.run (q58.run i)))))))))) (q8 (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run (q58.run i)))))))) (q34 (q41.run (q46.run (q54.run (q58.run i))))) (q55 (q58.run i))) q84 q82 :);
        have q86 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q57 _ q59 q85 q60 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds (fixed ℝ) q69 q57) _ q86 :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q6.run (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run (q58.run i))))))))) (@Transfer.Prog.models_empty q58.stage) q61 :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q29 _ R.val _ (fun i => q27 (q33.run (q41.run (q46.run (q54.run (q58.run i)))))) q139 q70 :); have q141 := (Transfer.Prog.models_push _ (fun ρ =>
        Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z R) _ x _ (fun i => q34 (q41.run (q46.run (q54.run (q58.run i))))) q140 q78 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z R) _ r _ (fun i => q47 (q54.run
        (q58.run i))) q141 (Rep.reidx (@Rep.reidx _ _ _ r q47 q48 q54) q58) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q8 (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run
        (q58.run i)))))))) q142 q74 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.2) ρ.1.2) (Call z r) _ t _ (fun i => q55 (q58.run i)) q143 (@Rep.reidx _ _ _ t q55 q56 q58) :);
        have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q138) _ q144 :); have q146 := (Transfer.tr_eq _ _ (ieval q69 q57) (meter z p x t) _ _ q87 q145 :); (Transfer.tr_arrow (Input.Good
        (feed z) q57) _ _ _ q66 q146 :) :); have q149 := (Transfer.tr_all _ _ (fun w => Input.Good (feed z) w → ieval q69 w = meter z p x t) (fun i w => Frame.Good (Production.frame (q2 (q6.run (q18.run (q26.run (q33.run (q41.run (q46.run
        (q54.run i))))))))) w → Frame.meter (Production.frame (q2 (q6.run (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run i))))))))) (q8 (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run i))))))) (q34 (q41.run (q46.run
        (q54.run i)))) (q55 i) w = Production.fee (q2 (q6.run (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run i)))))))) (q34 (q41.run (q46.run (q54.run i)))) (q8 (q18.run (q26.run (q33.run (q41.run (q46.run (q54.run i))))))) (q55 i))
        (@Transfer.tr_std q54.stage Type Oracle.World) q148 :); have q153 := (fun (q150 : ShelfModel.Sample) => have q151 := (q19 (q26.run (q33.run (q41.run (q46.run (q54.run q150))))) :); (@q0 _ _ q151 _ _ (q42 (q46.run (q54.run q150)))
        (q47 (q54.run q150)) (q55 q150) :) :); (Transfer.doneBase q54.stage _ (Transfer.finish _ _ q149 q153) :) :); (Transfer.discharge _ _ (Call z r) _ _ q53 q155 :) :); (Transfer.discharge _ _ (Horn z R) _ _ q45 q156 :) :);
        (Transfer.dischargeProof _ _ _ b _ q40 q157 :) :); (Transfer.discharge _ _ (Pool z R) _ _ q32 q158 :) :); (Transfer.discharge _ _ q29 _ _ q25 q159 :) :); (Transfer.dischargeProof _ _ _ hp _ q17 q160 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type Nat.Primes) q161 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q163 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q165 :)
      exact Transfer.doneClose _ _ q167); clear r x t p muted_meter hp h ht b; intro P p hp capture x b r t)
  intro w hw; exact P.meter hp b hw t

set_option maxHeartbeats 4000000 in
lemma bonus (hp : z.cfg.Has p) (h : z.Cued x r) (ht : z.Valid t) (hu : z.Valid u)
    (a : z.Bonus p x t u) :
    z.mute p x t ≤ z.mute p x u := by
  have l : z.meter p x (t+u) ≤ z.meter p x t := by
    (suffices q0 : ∀ (P : Production) (capture : Shape
       (Production.frame P).g) {r : Voice capture} {x : Bundle (Production.frame P).C capture} {p : Nat.Primes} {t u : Frame.Cmd (Production.frame P) r}, Production.Bonus P x p t u → Production.fee P x p
       (t + u) ≤ Production.fee P x p t from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Production
        let q7 := (Playhouse.showing z.toPlayhouse z.v).p
        let q10 := fixed Frame
        let q16 := Input.shapes (feed z)
        let q23 := Horn z R
        let q32 := Pool z R
        let q37 := Input.Voices (feed z) R
        let q43 := Call z r
        have q113 := fun (q63 : ShelfModel.Stage) => have q111 := (fun (q64 : ShelfModel.Sample → Production) (q65 : Rep q63 z.p q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ q64
          (@Transfer.Prog.models_empty q63) q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame
          (q64 i)) (@Transfer.Prog.models_empty q63) q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q68 :); have q110 := (fun (q70 : Reidx q63) (q71 : (i : ShelfModel.Sample) → Shape (Production.frame (q64
          (q70.run i))).g) (q72 : Rep q70.stage R.val q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q64 (q70.run i))) (@Transfer.Prog.models_empty q70.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx q63 q4 _ _ q64 q65 q70))) :);
          have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ R.val _ q71 q73 q72 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q74 :); have q109 := (fun (q76 : Reidx q70.stage)
          (q77 : (i : ShelfModel.Sample) → Bundle (Production.frame (q64 (q70.run (q76.run i)))).C (q71 (q76.run i))) (q78 : Rep q76.stage x q77) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ (fun i => q64
          (q70.run (q76.run i))) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q65 q70) q76) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q81 :); have q83 := (Transfer.Prog.models_push _
          (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q64 (q70.run (q76.run i)))) (@Transfer.Prog.models_empty q76.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ R.val _ (fun i =>
          q71 (q76.run i)) q83 (@Rep.reidx _ q16 _ R.val q71 q72 q76) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q84 :); have q107 := (fun (q79 : ShelfModel.Sample → Nat.Primes) (q80 : Rep q76.stage p q79) =>
          have q106 := (fun (q86 : Reidx q76.stage) (q87 : (i : ShelfModel.Sample) → Voice (q71 (q76.run (q86.run i)))) (q88 : Rep q86.stage r q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i =>
          Production.frame (q64 (q70.run (q76.run (q86.run i))))) (@Transfer.Prog.models_empty q86.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _
          (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q65 q70) q76) q86))) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ R.val _ (fun i => q71 (q76.run (q86.run i))) q89
          (@Rep.reidx _ q16 _ R.val _ (@Rep.reidx _ q16 _ R.val q71 q72 q76) q86) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q37 _ r _ q87 q90 q88 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Frame.Cmd ρ.1.1.2 ρ.2) _ _ q91 :); have q96 := (Rep.reidx (Rep.reidx (Rep.reidx q65 q70) q76) q86 :); have q105 := (fun (q93 : Reidx q86.stage) (q94 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (q64 (q70.run (q76.run
          (q86.run (q93.run i)))))) (q87 (q93.run i))) (q95 : Rep q93.stage (t + u) q94) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q64 (q70.run (q76.run (q86.run (q93.run i)))))
          (@Transfer.Prog.models_empty q93.stage) (Rep.reidx q96 q93) :); have q98 := (Rep.reidx (@Rep.reidx _ q16 _ R.val _ (@Rep.reidx _ q16 _ R.val q71 q72 q76) q86) q93 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Shape
          (Production.frame ρ.2).g) q16 _ R.val _ (fun i => q71 (q76.run (q86.run (q93.run i)))) q97 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) q32 _ x _ (fun i => q77 (q86.run
          (q93.run i))) q99 (@Rep.reidx _ q32 _ x _ (@Rep.reidx _ q32 _ x q77 q78 q86) q93) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q23 _ r _ (fun i => q87 (q93.run i)) q100 (Rep.reidx q88 q93) :);
          have q102 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q79 (q86.run (q93.run i))) q101 (Rep.reidx (Rep.reidx q80 q86) q93) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd
          (Production.frame ρ.1.1.1.1.2) ρ.1.2) q43 _ (t + u) _ q94 q102 q95 :); have q104 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Production.fee ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) _ (fixed ℝ) _ q103
          (@Transfer.tr_std q93.stage Type ℝ) :); (Transfer.doneBase q93.stage _ q104 :) :); (Transfer.discharge _ _ q43 _ _ q92 q105 :) :); (Transfer.discharge _ _ q23 _ _ q85 q106 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q76.stage Type Nat.Primes) q107 :) :); (Transfer.discharge _ _ q32 _ _ q75 q109 :) :); (Transfer.discharge _ _ q16 _ _ q69 q110 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type 2) Production) q111 :)
        have q180 := fun (q130 : ShelfModel.Stage) => have q178 := (fun (q131 : ShelfModel.Sample → Production) (q132 : Rep q130 z.p q131) => have q133 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ q131
          (@Transfer.Prog.models_empty q130) q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame
          (q131 i)) (@Transfer.Prog.models_empty q130) q134 :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q135 :); have q177 := (fun (q137 : Reidx q130) (q138 : (i : ShelfModel.Sample) → Shape (Production.frame
          (q131 (q137.run i))).g) (q139 : Rep q137.stage R.val q138) => have q140 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q131 (q137.run i))) (@Transfer.Prog.models_empty q137.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q137.stage) (@Rep.reidx q130 q4 _ _ q131 q132 q137))) :);
          have q141 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ R.val _ q138 q140 q139 :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q141 :); have q176 := (fun (q143 : Reidx q137.stage)
          (q144 : (i : ShelfModel.Sample) → Bundle (Production.frame (q131 (q137.run (q143.run i)))).C (q138 (q143.run i))) (q145 : Rep q143.stage x q144) => have q148 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _
          (fun i => q131 (q137.run (q143.run i))) (@Transfer.Prog.models_empty q143.stage) (Rep.reidx (Rep.reidx q132 q137) q143) :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q148 :);
          have q150 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q131 (q137.run (q143.run i)))) (@Transfer.Prog.models_empty q143.stage) q149 :); have q151 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) q16 _ R.val _ (fun i => q138 (q143.run i)) q150 (@Rep.reidx _ q16 _ R.val q138 q139 q143) :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q151 :); have q174 := (fun
          (q146 : ShelfModel.Sample → Nat.Primes) (q147 : Rep q143.stage p q146) => have q173 := (fun (q153 : Reidx q143.stage) (q154 : (i : ShelfModel.Sample) → Voice (q138 (q143.run (q153.run i)))) (q155 : Rep q153.stage r q154) =>
          have q156 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q131 (q137.run (q143.run (q153.run i))))) (@Transfer.Prog.models_empty q153.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10
          (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q153.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q132 q137) q143) q153))) :);
          have q157 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ R.val _ (fun i => q138 (q143.run (q153.run i))) q156 (@Rep.reidx _ q16 _ R.val _ (@Rep.reidx _ q16 _ R.val q138 q139 q143) q153) :);
          have q158 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q37 _ r _ q154 q157 q155 :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q158 :); have q163 := (Rep.reidx (Rep.reidx
          (Rep.reidx q132 q137) q143) q153 :); have q172 := (fun (q160 : Reidx q153.stage) (q161 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (q131 (q137.run (q143.run (q153.run (q160.run i)))))) (q154 (q160.run i)))
          (q162 : Rep q160.stage t q161) => have q164 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q131 (q137.run (q143.run (q153.run (q160.run i))))) (@Transfer.Prog.models_empty q160.stage)
          (Rep.reidx q163 q160) :); have q165 := (Rep.reidx (@Rep.reidx _ q16 _ R.val _ (@Rep.reidx _ q16 _ R.val q138 q139 q143) q153) q160 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Shape
          (Production.frame ρ.2).g) q16 _ R.val _ (fun i => q138 (q143.run (q153.run (q160.run i)))) q164 q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) q32 _ x _ (fun i => q144 (q153.run
          (q160.run i))) q166 (@Rep.reidx _ q32 _ x _ (@Rep.reidx _ q32 _ x q144 q145 q153) q160) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q23 _ r _ (fun i => q154 (q160.run i)) q167 (Rep.reidx q155 q160) :);
          have q169 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q146 (q153.run (q160.run i))) q168 (Rep.reidx (Rep.reidx q147 q153) q160) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd
          (Production.frame ρ.1.1.1.1.2) ρ.1.2) q43 _ t _ q161 q169 q162 :); have q171 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Production.fee ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) _ (fixed ℝ) _ q170
          (@Transfer.tr_std q160.stage Type ℝ) :); (Transfer.doneBase q160.stage _ q171 :) :); (Transfer.discharge _ _ q43 _ _ q159 q172 :) :); (Transfer.discharge _ _ q23 _ _ q152 q173 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q143.stage Type Nat.Primes) q174 :) :); (Transfer.discharge _ _ q32 _ _ q142 q176 :) :); (Transfer.discharge _ _ q16 _ _ q136 q177 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q130 (Type 2) Production) q178 :)
        have q199 := fun (q1 : ShelfModel.Stage) => have q197 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q195 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 q7) _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q9 :);
          have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q11 :); have q194 := (fun (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q5.run (q13.run i)))).g)
          (q15 : Rep q13.stage R.val q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q3 q5) q13))) :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ R.val _ q14 q17 q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q18 :); have q193 := (fun (q20 : Reidx q13.stage)
          (q21 : (i : ShelfModel.Sample) → Voice (q14 (q20.run i))) (q22 : Rep q20.stage r q21) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ (fun i => q2 (q5.run (q13.run (q20.run i))))
          (@Transfer.Prog.models_empty q20.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q20) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ R.val _ (fun i =>
          q14 (q20.run i)) q26 (@Rep.reidx _ q16 _ R.val q14 q15 q20) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q27 :); have q192 := (fun (q29 : Reidx q20.stage) (q30 : (i : ShelfModel.Sample) → Bundle
          (Production.frame (q2 (q5.run (q13.run (q20.run (q29.run i)))))).C (q14 (q20.run (q29.run i)))) (q31 : Rep q29.stage x q30) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i =>
          Production.frame (q2 (q5.run (q13.run (q20.run (q29.run i)))))) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _
          (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q20) q29))) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ R.val _ (fun i => q14 (q20.run
          (q29.run i))) q35 (@Rep.reidx _ q16 _ R.val _ (@Rep.reidx _ q16 _ R.val q14 q15 q20) q29) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q37 _ r _ (fun i => q21 (q29.run i)) q36 (Rep.reidx q22 q29) :);
          have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q38 :); have q190 := (fun (q33 : ShelfModel.Sample → Nat.Primes) (q34 : Rep q29.stage p q33) => have q189 := (fun (q40 : Reidx q29.stage)
          (q41 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (q2 (q5.run (q13.run (q20.run (q29.run (q40.run i))))))) (q21 (q29.run (q40.run i)))) (q42 : Rep q40.stage t q41) => have q44 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q20) q29) q40)) :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q20.run (q29.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) q44 :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ R.val _ (fun i => q14 (q20.run (q29.run (q40.run i)))) q45 (@Rep.reidx _ q16 _ R.val _ (@Rep.reidx _ q16 _ R.val _
          (@Rep.reidx _ q16 _ R.val q14 q15 q20) q29) q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q37 _ r _ (fun i => q21 (q29.run (q40.run i))) q46 (Rep.reidx (Rep.reidx q22 q29) q40) :);
          have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q47 :); have q188 := (fun (q49 : Reidx q40.stage) (q50 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (q2 (q5.run (q13.run (q20.run (q29.run
          (q40.run (q49.run i)))))))) (q21 (q29.run (q40.run (q49.run i))))) (q51 : Rep q49.stage u q50) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q13.run (q20.run (q29.run (q40.run
          (q49.run i))))))) (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q20) q29) q40) q49) :); have q53 := (Rep.reidx
          (@Rep.reidx _ q16 _ R.val _ (@Rep.reidx _ q16 _ R.val _ (@Rep.reidx _ q16 _ R.val q14 q15 q20) q29) q40) q49 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ R.val _ (fun i => q14
          (q20.run (q29.run (q40.run (q49.run i))))) q52 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) q23 _ r _ (fun i => q21 (q29.run (q40.run (q49.run i)))) q54 (@Rep.reidx _ q23 _ r _ (Rep.reidx
          (Rep.reidx q22 q29) q40) q49) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) q32 _ x _ (fun i => q30 (q40.run (q49.run i))) q55 (@Rep.reidx _ q32 _ x _
          (@Rep.reidx _ q32 _ x q30 q31 q40) q49) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q33 (q40.run (q49.run i))) q56 (Rep.reidx (Rep.reidx q34 q40) q49) :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.2) ρ.1.1.2) q43 _ t _ (fun i => q41 (q49.run i)) q57 (@Rep.reidx _ q43 _ t q41 q42 q49) :); have q59 := (Transfer.Prog.models_push _
          (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.2) ρ.1.1.1.2) q43 _ u _ q50 q58 q51 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Bonus ρ.1.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q59 :);
          have q187 := (fun (q61 : Reidx q49.stage) (q62 : ∀ (i : ShelfModel.Sample), Production.Bonus (q2 (q5.run (q13.run (q20.run (q29.run (q40.run (q49.run (q61.run i)))))))) (q30 (q40.run (q49.run (q61.run i)))) (q33 (q40.run (q49.run
          (q61.run i)))) (q41 (q49.run (q61.run i))) (q50 (q61.run i))) => have q114 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q20) q29) q40) q49) q61 :);
          have q115 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q13.run (q20.run (q29.run (q40.run (q49.run (q61.run i)))))))) (@Transfer.Prog.models_empty q61.stage) q114 :);
          have q116 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ R.val _ (fun i => q14 (q20.run (q29.run (q40.run (q49.run (q61.run i)))))) q115 (@Rep.reidx _ q16 _ R.val _ q53 q61) :);
          have q117 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) q32 _ x _ (fun i => q30 (q40.run (q49.run (q61.run i)))) q116 (@Rep.reidx _ q32 _ x _ (@Rep.reidx _ q32 _ x _
          (@Rep.reidx _ q32 _ x q30 q31 q40) q49) q61) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) q23 _ r _ (fun i => q21 (q29.run (q40.run (q49.run (q61.run i))))) q117 (@Rep.reidx _ q23 _ r _
          (@Rep.reidx _ q23 _ r _ (Rep.reidx (Rep.reidx q22 q29) q40) q49) q61) :); have q119 := (Rep.reidx (Rep.reidx (Rep.reidx q34 q40) q49) q61 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
          q33 (q40.run (q49.run (q61.run i)))) q118 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q20.run (q29.run (q40.run (q49.run
          (q61.run i))))))))) (@Transfer.Prog.models_empty q61.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q61.stage) q114)) :);
          have q122 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ R.val _ (fun i => q14 (q20.run (q29.run (q40.run (q49.run (q61.run i)))))) q121 (Rep.reidx q53 q61) :); have q123 := (Transfer.Prog.models_push _ (fun ρ =>
          Voice ρ.2) q37 _ r _ (fun i => q21 (q29.run (q40.run (q49.run (q61.run i))))) q122 (@Rep.reidx _ q23 _ r _ (@Rep.reidx _ q23 _ r _ (Rep.reidx (Rep.reidx q22 q29) q40) q49) q61) :); have q124 := (Transfer.Prog.models_push _
          (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Input.Cmd (feed z) r) _ t _ (fun i => q41 (q49.run (q61.run i))) q123 (@Rep.reidx _ q43 _ t _ (@Rep.reidx _ q43 _ t q41 q42 q49) q61) :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame.Cmd ρ.1.1.1.2 ρ.1.2) (Input.Cmd (feed z) r) _ u _ (fun i => q50 (q61.run i)) q124 (@Rep.reidx _ q43 _ u q50 q51 q61) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.instAddElCmd._proof_1
          (feed z) R r t u) _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.2) ρ.1.2) q43 _ (t + u) _ (fun i => q41 (q49.run (q61.run i)) + q50 (q61.run i)) q120 q126 :);
          have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q113) _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (meter z p x (t + u)) _ (fun i => Production.fee (q2 (q5.run (q13.run
          (q20.run (q29.run (q40.run (q49.run (q61.run i)))))))) (q30 (q40.run (q49.run (q61.run i)))) (q33 (q40.run (q49.run (q61.run i)))) (q41 (q49.run (q61.run i)) + q50 (q61.run i))) (@Transfer.Prog.models_empty q61.stage) q128 :);
          have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q180) _ (@Transfer.Prog.models_push _ _ _ q43 _ t _ _ q120 (@Rep.reidx _ q43 _ t _ (@Rep.reidx _ q43 _ t q41 q42 q49) q61)) :);
          have q182 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (meter z p x t) _ (fun i => Production.fee (q2 (q5.run (q13.run (q20.run (q29.run (q40.run (q49.run (q61.run i)))))))) (q30 (q40.run (q49.run (q61.run i)))) (q33
          (q40.run (q49.run (q61.run i)))) (q41 (q49.run (q61.run i)))) q129 q181 :); have q183 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q182 :); have q185 := (fun (q184 : ShelfModel.Sample) => q0 _ _ (q62 q184) :);
          (Transfer.doneBase q61.stage _ (Transfer.finish _ _ q183 q185) :) :); (Transfer.dischargeProof _ _ _ a _ q60 q187 :) :); (Transfer.discharge _ _ q43 _ _ q48 q188 :) :); (Transfer.discharge _ _ q43 _ _ q39 q189 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29.stage Type Nat.Primes) q190 :) :); (Transfer.discharge _ _ q32 _ _ q28 q192 :) :); (Transfer.discharge _ _ q23 _ _ q19 q193 :) :);
          (Transfer.discharge _ _ q16 _ _ q12 q194 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q195 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q197 :)
        exact Transfer.doneClose _ _ q199); clear r x t u p bonus hp h ht hu a; intro P capture r x p t u a); exact P.bonus_le a
  rw [← inf_eq_left,← z.mute_add p h ht hu]
  refine Zone.eq_of_le_of_dim_ge ((z.mute_add p h ht hu).le.trans inf_le_left) ?_
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (base z).G
   let q3 := Zone.dim (mute z p x t)
   let q4 := Zone.dim (mute z p x (t + u))
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Scale.R.val q3
   let q9 := Scale.R.val q4
   let q10 := Tropic.Op.sub q7 q8 q9
   have q11 := Tropic.Op.subRow q7 (meter z p x (t + u)) (meter z p x t)
   let q12 := Tropic.Step.one q7
   have q13 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                         q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) 5 (Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)) 23 rfl rfl
   have q14 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                         q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) 6 (meter z p x t) 23 rfl rfl
   have q15 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                         q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) 7 (meter z p x (t + u)) 23 rfl rfl
   have q16 := Tropic.Op.subRow q7 (Scale.R.val (Zone.dim (flood z p x))) q8
   have q17 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                         q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) 8 (Scale.R.val (Zone.dim (flood z p x)) - q8) 23 rfl rfl
   have q18 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                         q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) 4 q8 23 rfl rfl
   have q19 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                         q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) 9 (Scale.R.val (Zone.dim (flood z p x))) 23 rfl rfl
   have q20 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q16)
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q11) _ q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q10 _ (@Tropic.spot_intro q7 _ 2 q10 23 rfl rfl) q9 _ (@Tropic.spot_intro q7 _ 3 q9 23 rfl rfl) q8 _ (@Tropic.spot_intro q7 _ 4 q8 23 rfl rfl)
     (@Tropic.Op.subRow q7 q8 q9))) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 10 _ 23 rfl rfl) _ _ q14 _ _ q17 (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.rzPlus q7 _ _ (@Tropic.Lin.radd q7 _ _ _
     (@Tropic.spot_intro q7 _ 11 _ 23 rfl rfl) q9 _ (@Tropic.spot_intro q7 _ 3 q9 23 rfl rfl) _ _ q19 (@Tropic.Op.subRow q7 _ q9)) _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 0 _ 23 rfl rfl) _ _ q15 _ _
     (@Tropic.spot_intro q7 _ 11 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q24 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
   have q25 := Tropic.Op.leSub q7 (meter z p x (t + u)) (meter z p x t)
   have q26 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t))) q25 l
   have q27 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q13 q26)
   let q32 := Tropic.Step.two q7
   let q43 := Q 300000000
   have q45 := fun (q42 : Tropic.Good q7 false false q43) => @Iff.mp (0 < q43) (¬Tropic.Good q7 true true q43) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q43) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q43 true q42)
   have q46 := Tropic.Step.cmp_link q7 (Scale.v (base z).r) q43 q12 (@And.right _ _ (@QS_cmp _)) q45
   have q47 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                         q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) 1 q12 23 rfl rfl
   have q48 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                         q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) 2 q10 23 rfl rfl
   have q51 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                         q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) 10 (Scale.R.val (Zone.dim (flood z p x) - q3) - meter z p x t) 23 rfl rfl
   have q52 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2) q12 (Scale.R.val (Zone.dim (flood z p x) - q3) - meter z p x t)) (@Iff.refl _) (muted_meter _ hp h ht)
   have q53 := Tropic.checked q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                      q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q56 := Tropic.spot_intro q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                         q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) 0 (Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x
     (t + u)) 23 rfl rfl
   have q64 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2) q12 (Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u))) (@Iff.refl _) (muted_meter _ hp h (Input.Valid.add ht hu))
   have q66 := Tropic.checked q7 ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h =>
                                      q12) fun h => q10)) (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h =>
     meter z p x t) (Tropic.fork q7 7 (fun h => meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim
     (flood z p x) - q3) - meter z p x t) fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q68 := fun (q1 : ¬q3 ≤ q4) => have q31 := (fun (q29 : Tropic.Good q7 false false q10) => have q30 := (@Iff.mpr _ (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 q8 q9) (Tropic.Step.of_zero _ _ true q29) :); (q1 (Iff.mpr
     (@RTrop.le q2 q3 q4) q30) :) :); have q38 := (fun (q35 : q8 = q9) => have q36 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q8 q9) q35) :); have q37 := (@Iff.mpr _ (Tropic.Good q7 true true q10)
     (Tropic.Op.leSub q7 q8 q9) q36 :); (q1 (Iff.mpr (@RTrop.le q2 q3 q4) q37) :) :); have q39 := (Tropic.Op.impApp _ _ (@Scale.R.gap q2 q3 q4) (Iff.mpr (@Iff.refl _) q38) :); have q41 := (fun (q34 : ¬Tropic.Cmp q7 (Scale.v q2) q12 q10) =>
     @Iff.mp _ (¬¬Grow (Scale.v q2) 1 (q8 - q9)) (@Iff.refl _) q39 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ q48 (Classical.byContradiction q41) q46 (Tropic.Mag.rootMark q7 (Scale.v q2)) :);
     have q55 := (fun (q28 : Tropic.Promo q7 false q10 (Scale.R.val (Zone.dim (flood z p x) - q3) - meter z p x t)) => have q33 := (Tropic.Step.cmp_link _ q32 _ _ (@Tropic.Step.promo_cmp q7 q10 _ _ q28) q31 :);
     have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q7 _ _ q32 q10 _ q48 _ _ (@Tropic.spot_intro q7 _ 10 _ 23 rfl rfl) (@Tropic.Step.promo_cmp q7 q10 _ _ q28) q31 (@Tropic.Mag.twoMark q7 _)) :);
     have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q47 q52 q33 _ q50 q53 :); (Tropic.Mag.finish _ _ q54 :) :); have q60 := (fun (q58 : Tropic.Good q7 true true q10) => q1 (@Iff.mpr _ _ (@RTrop.le q2 q3 q4) (@Iff.mpr _ _
     (Tropic.Op.leSub q7 q8 q9) q58)) :); have q62 := (fun (q5 : ¬Tropic.Promo q7 true q10 (Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u))) => have q57 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q51 q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q56 q5) :); (Tropic.Lin.finish q7
     ({ base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x) - Zone.dim (mute z p x (t + u))) - meter z p x (t + u)) (Tropic.fork q7 1 (fun h => q12) fun h => q10))
          (Tropic.fork q7 3 (fun h => q9) (Tropic.fork q7 4 (fun h => q8) fun h => Tropic.Op.sub q7 (meter z p x (t + u)) (meter z p x t)))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => meter z p x t) (Tropic.fork q7 7 (fun h =>
     meter z p x (t + u)) fun h => Scale.R.val (Zone.dim (flood z p x)) - q8)) (Tropic.fork q7 9 (fun h => Scale.R.val (Zone.dim (flood z p x))) (Tropic.fork q7 10 (fun h => Scale.R.val (Zone.dim (flood z p x) - q3) - meter z p x t)
     fun h => Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (mute z p x (t + u)))))) }) true q10 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q7 _ 2 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
     (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q57) 0 (@Tropic.checked q7 _ _ 23 rfl rfl) q60 :) :);
     have q63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62) :); have q65 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.weak q7 _ _ q32 q10 _ q48 _ _ q56 q63 q31 (@Tropic.Mag.twoMark q7 _)) :);
     have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ q56 _ _ q47 q64 (Tropic.Step.cmp_link _ q32 _ _ q63 q31) _ q65 q66 :); (Tropic.Mag.finish _ _ q67 :)
   exact Classical.byContradiction q68)

end Run

end OAI.NumberTheory.EllipticRank.Casting
