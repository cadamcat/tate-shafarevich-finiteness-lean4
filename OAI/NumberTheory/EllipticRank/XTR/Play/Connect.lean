-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Accent

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
variable {Ω' : NSA.Obj.{0}} [HFinite Ω'] [Testable Ω'] [Nonempty Ω']
variable {W : B.Obj} {pos' : 0 < W.dim}

def active : Patch Bank Pairing :=
  Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (delta% ρ.2) ↪ Bool × Fin (delta% ρ.2)) (fun ρ => {
     toFun := fun i => (false, i), inj' := ((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact fun (q1 : Fin hpb0.snd) (q2 : Fin hpb0.snd) (q3 : (false, q1) = (false, q2)) => And.right
         (Prod.mk.inj q3)))) : ∀ (ρ : (_ : PUnit.{1}) × ℕ) (x x_1 : Fin (delta% ρ.2)), (fun i => (false, i)) x = (fun i => (false, i)) x_1 → x = x_1) ρ }) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (Patch Bank Pairing) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q13 := @And.right (false = false)
       have q14 := @Prod.mk.inj Bool
       have q18 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :);
         have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 506000000) q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q5 :); have q7 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin
         (q2 i)) q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q2 i)) q7 q10 :);
         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q11 :); have q15 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2 ↪ Bool × Fin ρ.2) (fun ρ =>
         { toFun := fun i => (false, i), inj' := fun x x_1 h => q13 (q14 h) }) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 506000000)) (Patch Bank Pairing) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q12 :);
         (Transfer.doneBase q1 _ q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
       exact Transfer.doneClose _ _ q18))

def engage (p : HPerm Bank) : HPerm Pairing := raise active p

theorem engage_live (p i) : engage p (ipair live i) = ipair live (p i) := by
  have k (j) : ipair live j = active j := by (suffices q0 : ∀ (capture : ℕ) (j : Fin capture), (false, j) = DFunLike.coe (F := Fin capture ↪ Bool × Fin capture) (β := fun (x : Fin capture) => Bool × Fin capture)
                                                ({ toFun := fun (i : Fin capture) => (false, i), inj' := active._proof_3 (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit capture) } : Fin capture ↪ Bool × Fin capture) j from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 let q4 := QN 506000000
                                                 have q27 := @And.right (false = false)
                                                 have q28 := @Prod.mk.inj.{0, 0} Bool
                                                 have q32 := fun (q15 : ShelfModel.Stage) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q15)
                                                   (@Transfer.tr_std q15 Type Bool) :); have q30 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q15 q4 q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q16
                                                   (@Transfer.Prog.models_empty q15) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q16 (@Transfer.Prog.models_empty q15) q17 :);
                                                   have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q16 i))
                                                   (@Transfer.Prog.models_empty q15) q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q16 i)) q22 q20 :);
                                                   have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i =>
                                                   Bool × Fin (q16 i)) q21 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q25 :); have q29 := (@Transfer.Prog.fits q15 ((_ : PUnit.{1}) × ℕ) (fun ρ =>
                                                   Fin ρ.2 ↪ Bool × Fin ρ.2) (fun ρ => { toFun := fun i => (false, i), inj' := fun x x_1 h => q27 (q28 h) }) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4)
                                                   (Patch Bank Pairing) (fun i => ⟨PUnit.unit, q16 i⟩) q18 q26 :); (Transfer.doneBase q15 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type ℕ) q30 :)
                                                 have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q42 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fin (q2
                                                   (q5.run i))) (q7 : Rep q5.stage j q6) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q5.stage)
                                                   (@Transfer.tr_std q5.stage Type Bool) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 (q5.run i))) q8
                                                   (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 _ _ q4 q2 q3 q5))) :);
                                                   have q10 := (@Transfer.Prog.models_push q5.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                   (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) live (fun i => ⟨⟨PUnit.unit, Bool⟩, Fin (q2 (q5.run i))⟩)
                                                   (fun i => false) q9 (@Transfer.tr_std q5.stage Bool false) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Bank _ j _ q6 q10 q7 :);
                                                   have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Bit Bank live j) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _
                                                   (fun i => Fin (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                   (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 _ _ q4 q2 q3 q5))) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i =>
                                                   Bool × Fin (q2 (q5.run i))) q13 (@Transfer.Prog.rep_readType _ _ _ _ _ q9) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run i))
                                                   (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q33 :);
                                                   have q35 := (@Transfer.Prog.models_push q5.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ↪ ρ.2) (Patch Bank Pairing) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                   Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bank) Pairing) active (fun i => ⟨⟨PUnit.unit, Fin (q2
                                                   (q5.run i))⟩, Bool × Fin (q2 (q5.run i))⟩) (fun i => { toFun := fun i_1 => (false, i_1), inj' := fun x x_1 h => q27 (q28 h) }) q14 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   ρ.1.1.2) Bank _ j _ q6 q35 q7 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 Bank Pairing active j) _ q36 :); have q38 := (Transfer.tr_eq _ _ (ipair live j)
                                                   (Patch.eval active j) _ _ q12 q37 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 (q2 (q5.run q39)) (q6 q39) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q38 q40) :) :);
                                                   (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q42 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q44 :)
                                                 exact Transfer.doneClose _ _ q46); clear j; intro capture j); rfl
  rw [k,k,engage,raise_hit]

theorem engage_spare (p i) : engage p (ipair spare i) = ipair spare i :=
  raise_miss p (by (suffices q0 : ∀ (capture : ℕ) (i i_1 : Fin capture), ¬(true, i) = DFunLike.coe (F := Fin capture ↪ Bool × Fin capture) (β := fun (x : Fin capture) => Bool × Fin capture)
                      ({ toFun := fun (i : Fin capture) => (false, i), inj' := active._proof_3 (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit capture) } : Fin capture ↪ Bool × Fin capture) i_1 from (by
                       set_option backward.isDefEq.respectTransparency false in
                       let q4 := QN 506000000
                       have q31 := @And.right (false = false)
                       have q32 := @Prod.mk.inj.{0, 0} Bool
                       have q36 := fun (q19 : ShelfModel.Stage) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q19)
                         (@Transfer.tr_std q19 Type Bool) :); have q34 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q19 q4 q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q20
                         (@Transfer.Prog.models_empty q19) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ =>
                         Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q20 i)) (@Transfer.Prog.models_empty q19) q24 :);
                         have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q20 i)) q26 q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :);
                         have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q20 i)) q25 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ↪ ρ.2) _ _ q29 :);
                         have q33 := (@Transfer.Prog.fits q19 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2 ↪ Bool × Fin ρ.2) (fun ρ => { toFun := fun i => (false, i), inj' := fun x x_1 h => q31 (q32 h) }) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                         ℕ) (fixed ℕ) Transfer.Prog.empty q4) (Patch Bank Pairing) (fun i => ⟨PUnit.unit, q20 i⟩) q22 q30 :); (Transfer.doneBase q19 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q34 :)
                       have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q50 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Fin (q2 (q5.run i)))
                         (q7 : Rep q5.stage i q6) => have q45 := (fun (q8 : NSA.Obj.El Bank) (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Fin (q2 (q5.run (q9.run i)))) (q11 : Rep q9.stage q8 q10) =>
                         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type Bool) :);
                         have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :);
                         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 (q5.run
                         (q9.run i)))) q12 q14 :); have q16 := (@Transfer.Prog.models_push q9.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                         (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) spare (fun i => ⟨⟨PUnit.unit, Bool⟩, Fin (q2 (q5.run (q9.run i)))⟩) (fun i =>
                         true) q15 (@Transfer.tr_std q9.stage Bool true) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Bank _ i _ (fun i => q6 (q9.run i)) q16 (Rep.reidx q7 q9) :);
                         have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Bit Bank spare i) _ q17 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q5.run (q9.run i)))
                         (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q36) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                         Type) (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q2 (q5.run (q9.run i)))) (@Transfer.Prog.models_empty q9.stage) q14 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type)
                         (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q2 (q5.run (q9.run i)))) q39 (@Transfer.Prog.rep_readType _ _ _ _ _ q15) :); have q41 := (@Transfer.Prog.models_push q9.stage
                         ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ↪ ρ.2) (Patch Bank Pairing) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                         (GermKit.U.standard Type) Transfer.Prog.empty Bank) Pairing) active (fun i => ⟨⟨PUnit.unit, Fin (q2 (q5.run (q9.run i)))⟩, Bool × Fin (q2 (q5.run (q9.run i)))⟩) (fun i =>
                         { toFun := fun i_1 => (false, i_1), inj' := fun x x_1 h => q31 (q32 h) }) q40 q38 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Bank _ q8 _ q10 q41 q11 :);
                         have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@Patch.eval._proof_1 Bank Pairing active q8) _ q42 :); have q44 := (Transfer.tr_eq _ _ (ipair spare i) (Patch.eval active q8) _ _ q18 q43 :);
                         (Transfer.tr_not _ _ q44 :) :); have q46 := (@Transfer.tr_all q5.stage Bank (fun i => Fin (q2 (q5.run i))) (fun i_1 => ipair spare i ≠ Patch.eval active i_1) (fun (i : ShelfModel.Sample) (i_1 : Fin (q2
                         (q5.run i))) => ¬(true, q6 i) = DFunLike.coe (F := Fin (q2 (q5.run i)) ↪ Bool × Fin (q2 (q5.run i))) (β := fun (x : Fin (q2 (q5.run i))) => Bool × Fin (q2
                         (q5.run i))) { toFun := fun (i_2 : Fin (q2 (q5.run i))) => (false, i_2), inj' := fun (x x_1 : Fin (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) PUnit.unit (q2 (q5.run i))).2) (h : (false, x) = (false, x_1)) => q31
                                          (q32 h) } i_1) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ q4 q2 q3 q5))) q45 :); have q48 := (fun
                         (q47 : ShelfModel.Sample) => q0 (q2 (q5.run q47)) (q6 q47) :); (Transfer.doneBase q5.stage _ (Transfer.finish _ _ q46 q48) :) :); (Transfer.discharge _ _ Bank _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q52 :)
                       exact Transfer.doneClose _ _ q54); clear i; intro capture i); simp)

namespace Deck
variable {d : Deck (room Ω pos)} {e : Deck (room Ω' pos')}

/-- Preserve matches along sample permutation between base waves. -/
def Shadow (d : Deck (room Ω pos)) (e : Deck (room Ω' pos'))
    (a : HPerm Ω) (b : HPerm Ω') :=
  ∀ r r' s, (d.base r s).pull a ≈ᵣ[peak G] d.base r' s →
    (e.base r s).pull b ≈ᵣ[peak H] e.base r' s

theorem Mirror.shadow {a b} (h : d.Mirror e a b) : d.Shadow e a b :=
  fun _ _ _ => h _ _

theorem Shadow.spot {a b} (h : d.Shadow e a b) {u v}
    (x : d.Spot a u v) : e.Spot b u v :=
  fun s => h _ _ _ (x s)

theorem Even.send (ev : d.Even) (sh : ∀ a, ∃ b, d.Shadow e a b) : e.Even := by
  intro p
  obtain ⟨a,x⟩ := ev p
  obtain ⟨b,h⟩ := sh a
  exact ⟨b,fun u => h.spot (x u)⟩

/-- Only require preservation when spare singletons match (both signs):
enough to retain active exchangeability. -/
theorem Even.release (ev : d.Even) (sh : ∀ a, d.Rest a → ∃ b, d.Shadow e a b) :
    e.Free := by
  intro p
  obtain ⟨a,x⟩ := ev (engage p)
  have r : d.Rest a := by intro i; simpa [engage_spare] using x (ipair spare i)
  obtain ⟨b,h⟩ := sh a r
  refine ⟨b,fun i => h.spot ?_⟩
  simpa [engage_live] using x (ipair live i)

theorem Accent.send {I : NSA.Obj.{0}} [HFinite I] {m : Menu I} {k} {a b}
    (ac : d.Accent k m a)
    (sh : ∀ p, d.Rest (a p) → d.Shadow e (a p) (b p)) :
    e.Accent k m b where
  rotate p i := (sh _ (ac.rotate_rest p)).spot (ac.rotate p i)
  plus p h s k := sh _ (ac.menu_rest p h) _ _ _ (ac.plus p h s k)
  minus p h s k := sh _ (ac.menu_rest p h) _ _ _ (ac.minus p h s k)
  rotate_rest p i := (sh _ (ac.rotate_rest p)).spot (ac.rotate_rest p i)
  menu_rest p h i := (sh _ (ac.menu_rest p h)).spot (ac.menu_rest p h i)

/-- Spare second-moment proxy preserved as well (so can slice). -/
theorem Rest.raw {a} (r : d.Rest a) (p : d.Plays) :
    (d.raw plus).pull a ≈ᵣ[peak G] d.raw plus :=
  p.hold _ _ _ le_rfl (fun i _ => r i)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
