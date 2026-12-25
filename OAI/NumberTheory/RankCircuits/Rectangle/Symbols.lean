-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Plates
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)

/-- Vertical local matrix -/
abbrev vertical (p : HPrime) (A : z.mat) : z.localMat p :=
  z.atPrime p (z.vert A)

end Params

namespace Plates
variable {plain : Bool} (z : Plates plain)

abbrev FliesB (s : Slot) (p : HPrime) (m n : Mode) (A : z.branch) :=
  z.Flies s p m n (z.atPrime p A)

abbrev FliesV (s : Slot) (p : HPrime) (m n : Mode) (A : z.mat) :=
  z.Flies s p m n (z.vertical p A)

/-- Model inclusion. -/
abbrev Sub (s : Slot) (p : HPrime) (m n : Mode) :=
  z.Flies s p m n 1

/-- Vertical -/
abbrev ver (s : Slot) (A : z.mat) := z.br s (z.vert A)

/-- Branch -/
abbrev brY (s : Slot) (p : HPrime) (m n : Mode) (A : z.branch) :=
  z.fly s p m n (z.atPrime p A)

/-- Vertical -/
abbrev verY (s : Slot) (p : HPrime) (m n : Mode) (A : z.mat) :=
  z.fly s p m n (z.vertical p A)

/-- Change of model -/
abbrev changeY (s : Slot) (p : HPrime) (m n : Mode) :=
  z.fly s p m n 1

/-- Lens projection low, from potentially wider support -/
def loOn (s t S : Slot) (p : HPrime) :=
  (z.lo s t p).comp (z.resY S s p .canon)

/-- Lens projection high, from potentially wider support -/
def hiOn (s t T : Slot) (p : HPrime) :=
  (z.hi s t p).comp (z.resY T t p .canon)

theorem legal_ver : Legal z.ver := by unfold ver; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (legal_br z J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
                                        (plot_id J_1)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Matrix ρ.2 ρ.2 ρ.1.2.K) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K) (fun ρ x => ρ.2)
  (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) z.toSettings.12) J_1) ‹Plot x_1›))
theorem legal_brY : Legal z.brY := by unfold brY; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Plot.app
                                        (Plot.app (Plot.app (legal_fly z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                        (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                        (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app
                                        (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)) (fun ρ => FinEmb ρ.1.1.1.2.K ρ.1.1.2 → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ x => ρ.2)
  (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_4) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (legal_auto z.L J_4)) ‹Plot x_4›))
theorem legal_verY : Legal z.verY := by unfold verY; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app (Plot.app
                                          (Plot.app (Plot.app (legal_fly z J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                          (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                          (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app
                                          (Plot.asLegal ‹Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) × (Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K)) (fun ρ => FinEmb ρ.1.1.1.2.K ρ.1.1.2 → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ x => ρ.2)
  (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_4) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (legal_auto z.L J_4)) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Matrix ρ.2 ρ.2 ρ.1.2.K) (fun ρ => Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.2 ρ.1.2 ρ.1.1.2.K) (fun ρ x => ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
  Matrix ρ.2 ρ.2 ρ.1.2.K) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty z.toAmbient.1) z.toSettings.12) J_4) ‹Plot x_4›))))
set_option maxRecDepth 100000 in
theorem legal_changeY : Legal z.changeY := by unfold changeY; (set_option backward.isDefEq.respectTransparency false in
                                                                        let q6 := internalSpace Dyn
                                                                        let q26 := z.toChassis
                                                                        let q27 := q26.k
                                                                        let q28 := NF.Gal q27
                                                                        let q29 := q26.L
                                                                        have q33 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × StationField)))
                                                                        let q48 := Space.hom q6 (Chassis.H q26).zoneSpace
                                                                        let q51 := Space.hom q6 q48
                                                                        exact fun (q1 : Probe) => have q53 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot) (q5 : Plot q4) => have q50 := (fun
                                                                          (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : Plot q9) => have q47 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                          (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → Mode) (q14 : Plot q13) => have q45 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj))
                                                                          (q17 : NSA.Obj.El q15.obj → Mode) (q18 : Plot q17) => have q19 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :); have q20 := (Plot.app
                                                                          (@legal_ieval_const q11.obj q7.obj q12 q15) q19 :); have q21 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q15) q20 :); have q22 := (Plot.app
                                                                          (@legal_fly plain z q15) (Plot.app (Plot.asLegal q5 q15) q21) :); have q23 := (Plot.app q22 (Plot.app (Plot.asLegal q10 q15) q20) :); have q24 := (Plot.app q23
                                                                          (Plot.app (Plot.asLegal q14 q15) q19) :); have q31 := (fun (q25 : NSA.Obj.El q15.obj) => NF.instOneElArrMat_1._proof_1 q27 (NF.fin q27 (q9 (ieval q12
                                                                          (ieval q16 q25)))) q28 q29 :); have q32 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q15 :); have q34 := (@legal_auto _ _ _ q33
                                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q27) q15 :); have q35 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                          Nat.Primes) q34 (Plot.app (Plot.asLegal q10 q15) q20) :); have q36 := (Transfer.Prog.plot_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) q35 :);
                                                                          have q37 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i => NF.fin q27 (q9 (ieval q12 (ieval q16 i)))) q32 q36 :); have q38 := (@legal_auto _ _ _
                                                                          (instAllLegalEl (GermKit.U.standard Type)) q28 q15 :); have q39 := (Transfer.Prog.plot_push _ (fun ρ => Type) q37 q38 :); have q40 := (@legal_auto _ _ _
                                                                          (instAllLegalEl (GermKit.U.standard Type)) q29 q15 :); have q41 := (Transfer.Prog.plot_push _ (fun ρ => Type) q39 q40 :); have q42 := (@legal_auto _ _ _
                                                                          (instAllLegalEl (fixed StationField)) q27 q15 :); have q43 := (Transfer.Prog.plot_push _ (fun ρ => StationField) q41 q42 :); (Plot.app (Plot.app q24 q18)
                                                                          (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q43) :) :); (@plot_fun q11 (fun i => Mode) (fun i x => Hom (Y z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i))
                                                                          (Y z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) x)) q6 ((Chassis.H q26).zoneSpace) (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x =>
                                                                          Hom.instLawZoneSpace) (fun i n => fly z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i) n 1) q45 :) :); (@plot_fun q7 (fun i => Mode) (fun i x =>
                                                                          (n : Mode) → Hom (Y z (q4 (ieval q8 i)) (q9 i) x) (Y z (q4 (ieval q8 i)) (q9 i) n)) q6 q48 (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x =>
                                                                          instLawForallHom) (fun i m n => fly z (q4 (ieval q8 i)) (q9 i) m n 1) q47 :) :); (@plot_fun q2 (fun i => HPrime) (fun i x => (m n : Mode) → Hom (Y z (q4 i) x m) (Y z
                                                                          (q4 i) x n)) q6 q51 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun i p m n => fly z (q4 i) p m n 1) q50 :) :);
                                                                          (@plot_fun q1 (fun i => Slot) (fun i x => (p : HPrime) → (m n : Mode) → Hom (Y z x p m) (Y z x p n)) q6 (Space.hom q6 q51) (fun i => instLawElInternalSpaceDyn
                                                                             (fixed Stamp)) (fun i x => instLawForallHom) (fun i s p m n => fly z s p m n 1) q53 :))
theorem legal_loOn : Legal z.loOn := by unfold loOn; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                          (Hom.legal_comp J_3) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)
                                          (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                          (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Lens z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
                                          (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3)
                                          (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_lo z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3)
                                          (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                          (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_resY z J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›) (legal_auto Mode.canon J_3))
theorem legal_hiOn : Legal z.hiOn := by unfold hiOn; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
                                          (Hom.legal_comp J_3) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)
                                          (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                          (plot_id J_3))))) ‹Plot x_3›) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Lens z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                          (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                          (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (legal_hi z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
                                          (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                          (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)) (Plot.app (Plot.app (Plot.app (Plot.app (legal_resY z J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
  (plot_id J_3)))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›) (legal_auto Mode.canon J_3))

example : Legal z.Flies := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Transfer.Prog.plot_readProp
                                ((ρ : (_ : (_ : (_ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K p → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop)) × Stamp) × Nat.Primes) × Gauge) × Gauge) × (FinEmb ρ.1.1.1.1.1.1.2.K ρ.1.1.2 → Gal(ρ.1.1.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2.K))
                                (fun ρ => ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K p → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop)) × Stamp) × Nat.Primes) × Gauge) × Gauge) (fun ρ =>
  FinEmb ρ.1.1.1.1.1.1.2.K ρ.1.1.2 → Gal(ρ.1.1.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2.K) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K p → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop)) × Stamp) × Nat.Primes) × Gauge) (fun ρ => Gauge)
  (Transfer.Prog.plot_push ((_ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K p → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop)) × Stamp) × Nat.Primes) (fun ρ =>
  Gauge) (Transfer.Prog.plot_push ((_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K p → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop)) × Stamp) (fun ρ => Nat.Primes)
  (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Type) × (Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K p → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop)) (fun ρ => Stamp) (legal_auto
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Stamp → (p : Nat.Primes) → Gauge → Gauge → (FinEmb ρ.1.2.K p → Gal(ρ.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.2.K) → Prop) (Params.Passports z.toParams) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) z.toSettings.12) z.printing.12) J_4) (Plot.app
  (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4)
  (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_4) (Plot.app
  (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹Plot x_4›)
example : Legal (fun (s : Slot) (t : Slot) (p : HPrime) (x : ℝˢ) =>
    ((z.lo s t p).comp (z.ey s p x)).range.dim) := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Obj.Sub.legal_dim J_3) (Plot.app (Plot.app (Plot.app (legal_Lens z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Hom.legal_range J_3) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_3) ‹Plot x_3›) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_Lens z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_3) (Plot.app (Plot.app (Sheets.legal_Vy z.toSheets J_3) ‹Plot x_3›) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_Y z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (legal_auto Mode.canon J_3))) (Plot.app (Plot.app (Plot.app (legal_Lens z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_lo z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (legal_ey z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)))

end Plates

namespace Params
variable (z : Params)

/-- Hypothesis for the lens operations. Low s, high t, shift k powers. -/
def Pairing (s t : Slot) (p : HPrime) (k : ℕˢ) : Prop :=
  z.Live s ∧ z.Live t ∧ z.Has p ∧ 0 < k ∧
    t.a = (p.num ^ k) * s.a ∧ t.b = (p.num ^ k) * s.b

namespace Pairing
variable {z} {s t : Slot} {p : HPrime} {k : ℕˢ}

theorem low (h : z.Pairing s t p k) : z.Live s := h.1
theorem high (h : z.Pairing s t p k) : z.Live t := h.2.1
theorem has (h : z.Pairing s t p k) : z.Has p := h.2.2.1
theorem pos (h : z.Pairing s t p k) : 0 < k := h.2.2.2.1
theorem left (h : z.Pairing s t p k) : t.a = (p.num ^ k) * s.a := h.2.2.2.2.1
theorem right (h : z.Pairing s t p k) : t.b = (p.num ^ k) * s.b := h.2.2.2.2.2

end Pairing

end Params
end OAI.NumberTheory.RankCircuits.Square
