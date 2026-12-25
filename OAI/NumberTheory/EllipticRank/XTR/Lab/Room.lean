-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Bits
public import OAI.NumberTheory.RankCircuits.HPerm

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

abbrev room (Ω : NSA.Obj.{0}) [HFinite Ω] [Testable Ω] [Nonempty Ω] {V : C.Obj}
    (pos : 0 < V.dim) : Lab C where
  Ω := Ω
  V _ := V
  legal_V := by exact fun I => plot_fun fun J r x a => legal_auto V J
  pos := by rwa [ravg_const]

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

@[simp] theorem room_mass : (room Ω pos).mass = V.dim := ravg_const (I := Ω) V.dim

theorem room_mean (f : Ω → G.R) (l : Legal f) :
    (room Ω pos).mean f = ravg (fun w => f w / V.dim) := by
  rw [mean, room_mass]
  simp only [div_eq_inv_mul]; rw [ravg_mul _ l]

variable (g : HPerm Ω) {p : G.R}

theorem room_perm (pos : 0 < V.dim) (f : Ω → G.R) (l : Legal f) :
    (room Ω pos).mean (fun w => f (g w)) = (room Ω pos).mean f := by
  unfold mean; rw [ravg_reindex g (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
                                        (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
    (HEquiv Ω Ω) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Ω) Ω) g) J) a))
    (HEquiv.equiv g).bijective l]

namespace Cut
variable (X Y : (room Ω pos).Cut)

def pull : (room Ω pos).Cut := ⟨fun w => X (g w), by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_val J) (legal_auto X J)) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Ω Ω) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty Ω) Ω) g) J) a))⟩
theorem legal_pull : Legal (pull (Ω := Ω) (pos := pos)) := by unfold pull; (set_option backward.isDefEq.respectTransparency false in
                                                                                     rename_i qi1 qi2 qi3
                                                                                     let q6 := internalSpace Dyn
                                                                                     let q10 := room Ω pos
                                                                                     let q12 := Space.hom q6 C.zoneSpace
                                                                                     let q16 := q10.Ω
                                                                                     have q23 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                                                     let q24 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                       (GermKit.U.standard Type) Transfer.Prog.empty Ω) Ω
                                                                                     let q26 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 ≃ ρ.2
                                                                                     have q66 := fun (q51 : NSA.Obj.El (HPerm Ω)) (q52 : Cut q10) (q53 : Probe) => have q64 := (fun (q54 : Probe) (q55 : NSA.Obj.El (Arr q54.obj q53.obj))
                                                                                       (q56 : NSA.Obj.El q54.obj → NSA.Obj.El q16) (q57 : Plot q56) => have q58 := (@legal_auto _ _ _ (@instAllLegal G κ C q10) q52 q54 :); have q60 := (fun
                                                                                       (q59 : NSA.Obj.El q54.obj) => @HEquiv.eval._proof_1 Ω Ω q51 (q56 q59) :); have q61 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option
                                                                                       (Sigma q26)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q26 (HEquiv Ω Ω) q24 q51) q54 :); have q62 := (Transfer.Prog.plot_push _
                                                                                       (fun ρ => ρ.1.1.2) q61 q57 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_val G κ C q10 q54) q58) (fun i => HEquiv.eval q51 (q56 i))
                                                                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q62) :) :);
                                                                                       (@plot_fun q53 (fun i => NSA.Obj.El q16) (fun i x => Obj.Sub (q10.V (HEquiv.eval q51 x))) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn q16)
                                                                                          (fun i x => Sub.instLawZoneSpace) (fun i w => q52.val (HEquiv.eval q51 w)) q64 :)
                                                                                     exact fun (q1 : Probe) => have q68 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (HPerm Ω))
                                                                                       (q5 : Plot q4) => have q50 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Cut q10) (q11 : Plot q9) =>
                                                                                       have q30 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q7.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El q16) (q17 : Plot q15) =>
                                                                                       have q18 := (Plot.app (@legal_ieval_const q13.obj q7.obj q14 q13) (plot_id q13) :); have q19 := (Plot.app (@legal_val G κ C q10 q13) (Plot.app
                                                                                       (Plot.asLegal q11 q13) q18) :); have q22 := (fun (q20 : NSA.Obj.El q13.obj) => @HEquiv.eval._proof_1 Ω Ω (q4 (ieval q8 (ieval q14 q20))) (q15 q20) :);
                                                                                       have q25 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q13) q18 :); have q27 := (Transfer.Prog.plot_push _ q26 (@legal_auto _ _ _ q23 q24 q13)
                                                                                       (Plot.app (Plot.asLegal q5 q13) q25) :); have q28 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q27 q17 :); (@Plot.app _ _ _ _ _ _ _ _ q19 (fun i =>
                                                                                       HEquiv.eval (q4 (ieval q8 (ieval q14 i))) (q15 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q28) :) :); have q31 := (@plot_fun q7 (fun i =>
                                                                                       NSA.Obj.El q16) (fun i x => Obj.Sub (q10.V (HEquiv.eval (q4 (ieval q8 i)) x))) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn q16) (fun i x =>
                                                                                       Sub.instLawZoneSpace) (fun i w => (q9 i).val (HEquiv.eval (q4 (ieval q8 i)) w)) q30 :);
                                                                                       have q48 : (∀ (q32 : NSA.Obj.El q7.obj) (q33 : Probe), Plot fun (i : NSA.Obj.El q33.obj) (w : NSA.Obj.El q16) => (q9 q32).val (HEquiv.eval (q4
                                                                                         (ieval q8 q32)) w)) := (fun (q32 : NSA.Obj.El q7.obj) => let q40 := (q4 (ieval q8 q32) :); (fun (q33 : Probe) => have q45 := (fun (q34 : Probe)
                                                                                       (q35 : NSA.Obj.El (Arr q34.obj q33.obj)) (q36 : NSA.Obj.El q34.obj → NSA.Obj.El q16) (q37 : Plot q36) => have q38 := (@legal_auto _ _ _
                                                                                       (@instAllLegal G κ C q10) (q9 q32) q34 :); have q41 := (fun (q39 : NSA.Obj.El q34.obj) => @HEquiv.eval._proof_1 Ω Ω q40 (q36 q39) :);
                                                                                       have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option (Sigma q26)))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) q26
                                                                                       (HEquiv Ω Ω) q24 q40) q34 :); have q43 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q42 q37 :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                                       (@legal_val G κ C q10 q34) q38) (fun i => HEquiv.eval q40 (q36 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q43) :) :); (@plot_fun q33 (fun i =>
                                                                                       NSA.Obj.El q16) (fun i x => Obj.Sub (q10.V (HEquiv.eval q40 x))) q6 C.zoneSpace (fun i => instLawElInternalSpaceDyn q16) (fun i x =>
                                                                                       Sub.instLawZoneSpace) (fun i w => (q9 q32).val (HEquiv.eval q40 w)) q45 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mk G κ C q10 q7) q31) q48
                                                                                       (@plot_proof q7 _ q48) :) :); (@plot_fun q2 (fun i => Cut q10) (fun i x => Cut q10) q12 q12 (fun i => instLawHomInternalSpaceDynZoneSpace) (fun i x =>
                                                                                       instLawHomInternalSpaceDynZoneSpace) (fun i X => { val := fun w => X.val (HEquiv.eval (q4 i) w), legal := q66 (q4 i) X }) q50 :) :);
                                                                                       (@plot_fun q1 (fun i => NSA.Obj.El (HPerm Ω)) (fun i x => Cut q10 → Cut q10) q6 (Space.hom q12 q12) (fun i => instLawElInternalSpaceDyn (HPerm Ω))
                                                                                          (fun i x => instLawForallHom) (fun i g X => { val := fun w => X.val (HEquiv.eval g w), legal := q66 g X }) q68 :))
theorem pull_val (w) : X.pull g w = X (g w) := rfl

@[simp] theorem pull_self : X.pull 1 = X := by
  (suffices q0 : ∀ (w : NSA.Obj.El Ω), X.val (HEquiv.eval 1 w) = X.val w from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q1 := @id (∀ (w : NSA.Obj.El (room Ω pos).Ω), (pull 1 X).val w = X.val w) q0
      exact pilot_eq _ _ q1)); intro w; rw [HPerm.one_apply]

theorem pull_mul (h) : X.pull (g * h) = (X.pull g).pull h := by
  (suffices q0 : ∀ (w : NSA.Obj.El Ω), X.val (HEquiv.eval (g * h) w) = X.val (HEquiv.eval g (HEquiv.eval h w)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q1 := @id (∀ (w : NSA.Obj.El (room Ω pos).Ω), (pull (g * h) X).val w = (pull h (pull g X)).val w) q0
      exact pilot_eq _ _ q1)); intro w; rw [HPerm.mul_apply]

@[simp] theorem pull_dim : (X.pull g).dim = X.dim :=
  room_perm (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (Plot.app ((room Ω pos).legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) g pos (fun w => (X w).dim)

@[simp] theorem pull_leak : (X.pull g).leak (Y.pull g) = X.leak Y :=
  room_perm (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J) (Plot.app ((room Ω pos).legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app (Plot.app (legal_val J)
    (legal_auto Y J)) a)) g pos (fun w => (X w).leak (Y w))

end Cut

namespace Ray
variable (X Y : (room Ω pos).Ray)

def pull : (room Ω pos).Ray := ⟨fun w => X (g w), by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_val J) (legal_auto X J)) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Ω Ω) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty Ω) Ω) g) J) a))⟩
set_option maxHeartbeats 4000000 in
theorem legal_pull : Legal (pull (Ω := Ω) (pos := pos)) := by unfold pull; exact fun (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => NSA.Obj.El (HPerm Ω)) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (HPerm Ω)) => Ray (room Ω pos) → Ray
                                                                (room Ω pos)) (internalSpace Dyn) (Space.hom (Space.hom (internalSpace Dyn) (Flag.space C)) (Space.hom (internalSpace Dyn) (Flag.space C))) (fun (i : NSA.Obj.El ↑I) =>
                                                                instLawElInternalSpaceDyn (HPerm Ω)) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (HPerm Ω)) => instLawForallHom) (fun (i : NSA.Obj.El ↑I) (g : NSA.Obj.El (HPerm Ω)) (X : Ray
  (room Ω pos)) =>
                                                                         { val := fun (w : NSA.Obj.El (room Ω pos).Ω) => X.val
                                                                             (HEquiv.eval g w), legal := (fun {G : Scale} {κ : Sig G} {C : HX G κ} {Ω : Obj} [HFinite Ω] [Testable Ω] [Nonempty
                                                                           (NSA.Obj.El Ω)] {V : HX.Obj C} {pos : 0 < dim V} (g : NSA.Obj.El (HPerm Ω)) (X : Ray (room Ω pos)) (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => NSA.Obj.El
                                                                           (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Obj.Flag ((room Ω pos).V (HEquiv.eval g x))) (internalSpace Dyn) (Flag.space C) (fun
                                                                           (i : NSA.Obj.El ↑I) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Flag.instLawSpace) (fun
                                                                           (i : NSA.Obj.El ↑I) (w : NSA.Obj.El (room Ω pos).Ω) => X.val (HEquiv.eval g w)) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El
                                                                           (room Ω pos).Ω) (a : Plot x) => @Plot.app J (fun (i : NSA.Obj.El ↑J) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J) (x : NSA.Obj.El (room Ω pos).Ω) =>
                                                                           Obj.Flag ((room Ω pos).V x)) (internalSpace Dyn) (Flag.space C) (fun (i : NSA.Obj.El ↑J) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J)
                                                                           (x : NSA.Obj.El (room Ω pos).Ω) => Flag.instLawSpace) (fun (i : NSA.Obj.El ↑J) => X.val) (@Plot.app J (fun (i : NSA.Obj.El ↑J) => Ray (room Ω pos)) (fun
                                                                           (i : NSA.Obj.El ↑J) (x : Ray (room Ω pos)) => (w : NSA.Obj.El (room Ω pos).Ω) → Obj.Flag ((room Ω pos).V w)) (Space.hom (internalSpace Dyn) (Flag.space C))
                                                                           (Space.hom (internalSpace Dyn) (Flag.space C)) (fun (i : NSA.Obj.El ↑J) => instLawHomInternalSpaceDynSpace) (fun (i : NSA.Obj.El ↑J) (x : Ray (room Ω pos)) =>
                                                                           instLawForallHom) (fun (x : NSA.Obj.El ↑J) => val) (legal_val J) (fun (i : NSA.Obj.El ↑J) => X) (@legal_auto (Ray (room Ω pos)) (Space.hom (internalSpace Dyn)
                                                                           (Flag.space C)) instLawHomInternalSpaceDynSpace instAllLegal X J)) (fun (i : NSA.Obj.El ↑J) => HEquiv.eval g (x i)) (Transfer.Prog.plot_read
                                                                           ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) =>
                                                                           ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                                                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) => ρ.1.1.2) (@legal_auto (NSA.Obj.El
                                                                           (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed (Option
                                                                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))) (NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)))))
                                                                           (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 ≃ ρ.2) (HEquiv Ω Ω) (Transfer.Prog.push
                                                                           ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
                                                                             (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                                                (GermKit.U.standard Type) Transfer.Prog.empty Ω) Ω) g) J) a))) g X }) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (HPerm Ω)) (a : Plot x) => @plot_fun J (fun (i : NSA.Obj.El ↑J) => Ray (room Ω pos)) (fun (i : NSA.Obj.El ↑J) (x : Ray (room Ω pos)) => Ray (room Ω pos)) (Space.hom (internalSpace Dyn) (Flag.space C)) (Space.hom (internalSpace Dyn) (Flag.space C)) (fun (i : NSA.Obj.El ↑J) => instLawHomInternalSpaceDynSpace) (fun (i : NSA.Obj.El ↑J) (x : Ray (room Ω pos)) => instLawHomInternalSpaceDynSpace) (fun (i : NSA.Obj.El ↑J) (X : Ray (room Ω pos)) =>
                                                                         { val := fun (w : NSA.Obj.El (room Ω pos).Ω) => X.val (HEquiv.eval
                                                                             (x i) w), legal := (fun {G : Scale} {κ : Sig G} {C : HX G κ} {Ω : Obj} [HFinite Ω] [Testable Ω] [Nonempty
                                                                           (NSA.Obj.El Ω)] {V : HX.Obj C} {pos : 0 < dim V} (g : NSA.Obj.El (HPerm Ω)) (X : Ray (room Ω pos)) (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => NSA.Obj.El
                                                                           (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Obj.Flag ((room Ω pos).V (HEquiv.eval g x))) (internalSpace Dyn) (Flag.space C) (fun
                                                                           (i : NSA.Obj.El ↑I) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Flag.instLawSpace) (fun
                                                                           (i : NSA.Obj.El ↑I) (w : NSA.Obj.El (room Ω pos).Ω) => X.val (HEquiv.eval g w)) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El
                                                                           (room Ω pos).Ω) (a : Plot x) => @Plot.app J (fun (i : NSA.Obj.El ↑J) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J) (x : NSA.Obj.El (room Ω pos).Ω) =>
                                                                           Obj.Flag ((room Ω pos).V x)) (internalSpace Dyn) (Flag.space C) (fun (i : NSA.Obj.El ↑J) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J)
                                                                           (x : NSA.Obj.El (room Ω pos).Ω) => Flag.instLawSpace) (fun (i : NSA.Obj.El ↑J) => X.val) (@Plot.app J (fun (i : NSA.Obj.El ↑J) => Ray (room Ω pos)) (fun
                                                                           (i : NSA.Obj.El ↑J) (x : Ray (room Ω pos)) => (w : NSA.Obj.El (room Ω pos).Ω) → Obj.Flag ((room Ω pos).V w)) (Space.hom (internalSpace Dyn) (Flag.space C))
                                                                           (Space.hom (internalSpace Dyn) (Flag.space C)) (fun (i : NSA.Obj.El ↑J) => instLawHomInternalSpaceDynSpace) (fun (i : NSA.Obj.El ↑J) (x : Ray (room Ω pos)) =>
                                                                           instLawForallHom) (fun (x : NSA.Obj.El ↑J) => val) (legal_val J) (fun (i : NSA.Obj.El ↑J) => X) (@legal_auto (Ray (room Ω pos)) (Space.hom (internalSpace Dyn)
                                                                           (Flag.space C)) instLawHomInternalSpaceDynSpace instAllLegal X J)) (fun (i : NSA.Obj.El ↑J) => HEquiv.eval g (x i)) (Transfer.Prog.plot_read
                                                                           ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) =>
                                                                           ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                                                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) => ρ.1.1.2) (@legal_auto (NSA.Obj.El
                                                                           (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed (Option
                                                                           ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))) (NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)))))
                                                                           (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 ≃ ρ.2) (HEquiv Ω Ω) (Transfer.Prog.push
                                                                           ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type)
                                                                             (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type)
                                                                                (GermKit.U.standard Type) Transfer.Prog.empty Ω) Ω) g) J) a))) (x i) X }) fun (J_1 : Probe) (r : NSA.Obj.El (Arr ↑J_1 ↑J)) (x_1 : NSA.Obj.El ↑J_1 → Ray (room Ω pos)) (a_1 : Plot x_1) => @Plot.app J_1 (fun (i : NSA.Obj.El ↑J_1) => Legal fun (w : NSA.Obj.El (room Ω pos).Ω) => (x_1 i).val (HEquiv.eval (x (ieval r i)) w)) (fun (i : NSA.Obj.El ↑J_1) (x : Legal fun (w : NSA.Obj.El (room Ω pos).Ω) => (x_1 i).val (HEquiv.eval (x (ieval r i)) w)) => Ray (room Ω pos)) (trivialSpace Unit) (Space.hom (internalSpace Dyn) (Flag.space C)) (fun (i : NSA.Obj.El ↑J_1) => instLawTrivialSpaceUnit (Legal fun (w : NSA.Obj.El (room Ω pos).Ω) => (x_1 i).val (HEquiv.eval (x (ieval r i)) w))) (fun (i : NSA.Obj.El ↑J_1) (x : Legal fun (w : NSA.Obj.El (room Ω pos).Ω) => (x_1 i).val (HEquiv.eval (x (ieval r i)) w)) => instLawHomInternalSpaceDynSpace) (fun (i : NSA.Obj.El ↑J_1) => mk fun (w : NSA.Obj.El (room Ω pos).Ω) => (x_1 i).val (HEquiv.eval (x (ieval r i)) w)) (@Plot.app J_1 (fun (i : NSA.Obj.El ↑J_1) => (w : NSA.Obj.El (room Ω pos).Ω) → Obj.Flag ((room Ω pos).V w)) (fun (i : NSA.Obj.El ↑J_1) (x : (w : NSA.Obj.El (room Ω pos).Ω) → Obj.Flag ((room Ω pos).V w)) => Legal x → Ray (room Ω pos)) (Space.hom (internalSpace Dyn) (Flag.space C)) (Space.hom (trivialSpace Unit) (Space.hom (internalSpace Dyn) (Flag.space C))) (fun (i : NSA.Obj.El ↑J_1) => instLawForallHom) (fun (i : NSA.Obj.El ↑J_1) (x : (w : NSA.Obj.El (room Ω pos).Ω) → Obj.Flag ((room Ω pos).V w)) => instLawForallHom) (fun (x : NSA.Obj.El ↑J_1) => mk) (legal_mk J_1) (fun (i : NSA.Obj.El ↑J_1) (w : NSA.Obj.El (room Ω pos).Ω) => (x_1 i).val (HEquiv.eval (x (ieval r i)) w)) (@plot_fun J_1 (fun (i : NSA.Obj.El ↑J_1) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J_1) (x_2 : NSA.Obj.El (room Ω pos).Ω) => Obj.Flag ((room Ω pos).V (HEquiv.eval (x (ieval r i)) x_2))) (internalSpace Dyn) (Flag.space C) (fun (i : NSA.Obj.El ↑J_1) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J_1) (x_2 : NSA.Obj.El (room Ω pos).Ω) => Flag.instLawSpace) (fun (i : NSA.Obj.El ↑J_1) (w : NSA.Obj.El (room Ω pos).Ω) => (x_1 i).val (HEquiv.eval (x (ieval r i)) w)) fun (J_2 : Probe) (r_1 : NSA.Obj.El (Arr ↑J_2 ↑J_1)) (x_2 : NSA.Obj.El ↑J_2 → NSA.Obj.El (room Ω pos).Ω) (a_2 : Plot x_2) => @Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El (room Ω pos).Ω) => Obj.Flag ((room Ω pos).V x)) (internalSpace Dyn) (Flag.space C) (fun (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El (room Ω pos).Ω) => Flag.instLawSpace) (fun (i : NSA.Obj.El ↑J_2) => (x_1 (ieval r_1 i)).val) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => Ray (room Ω pos)) (fun (i : NSA.Obj.El ↑J_2) (x : Ray (room Ω pos)) => (w : NSA.Obj.El (room Ω pos).Ω) → Obj.Flag ((room Ω pos).V w)) (Space.hom
                                                                         (internalSpace Dyn) (Flag.space C)) (Space.hom (internalSpace Dyn) (Flag.space C)) (fun (i : NSA.Obj.El ↑J_2) => instLawHomInternalSpaceDynSpace) (fun (i : NSA.Obj.El ↑J_2) (x : Ray (room Ω pos)) => instLawForallHom) (fun (x : NSA.Obj.El ↑J_2) => val) (legal_val J_2) (fun (i : NSA.Obj.El ↑J_2) => x_1 (ieval r_1 i)) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_1) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J_1) => Ray (room Ω pos)) (internalSpace Dyn) (Space.hom (internalSpace Dyn) (Flag.space C)) (fun (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_1) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J_1) => instLawHomInternalSpaceDynSpace) (fun (x : NSA.Obj.El ↑J_2) => x_1) (@Plot.asLegal J_1 (fun (i : NSA.Obj.El ↑J_1) => Ray (room Ω pos)) (Space.hom (internalSpace Dyn) (Flag.space C)) (fun (i : NSA.Obj.El ↑J_1) => instLawHomInternalSpaceDynSpace) x_1 a_1 J_2) (fun (i : NSA.Obj.El ↑J_2) => ieval r_1 i) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_2) (fun (i x : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_1) (internalSpace Dyn) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_2) (fun (i x : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_1) (fun (x : NSA.Obj.El ↑J_2) => ieval r_1) (legal_ieval_const r_1 J_2) (fun (i : NSA.Obj.El ↑J_2) => i) (plot_id J_2)))) (fun (i : NSA.Obj.El ↑J_2) => HEquiv.eval (x (ieval r (ieval r_1 i))) (x_2 i)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 ≃ ρ.2) (@legal_auto (NSA.Obj.El (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))) (NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Ω) Ω) J_2) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J) => NSA.Obj.El (HPerm Ω)) (internalSpace Dyn) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J) => instLawElInternalSpaceDyn (HPerm Ω)) (fun (x_3 : NSA.Obj.El ↑J_2) => x) (@Plot.asLegal J (fun (i : NSA.Obj.El ↑J) => NSA.Obj.El (HPerm Ω)) (internalSpace Dyn)
                                                                         (fun (i : NSA.Obj.El ↑J) => instLawElInternalSpaceDyn
                                                                            (HPerm Ω)) x a J_2) (fun (i : NSA.Obj.El ↑J_2) => ieval r (ieval r_1 i)) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_1) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J_1) => NSA.Obj.El ↑J) (internalSpace Dyn) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_1) (fun (i : NSA.Obj.El ↑J_2) (x : NSA.Obj.El ↑J_1) => instLawElInternalSpaceDyn ↑J) (fun (x : NSA.Obj.El ↑J_2) => ieval r) (legal_ieval_const r J_2) (fun (i : NSA.Obj.El ↑J_2) => ieval r_1 i) (@Plot.app J_2 (fun (i : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_2) (fun (i x : NSA.Obj.El ↑J_2) => NSA.Obj.El ↑J_1) (internalSpace Dyn) (internalSpace Dyn) (fun (i : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_2) (fun (i x : NSA.Obj.El ↑J_2) => instLawElInternalSpaceDyn ↑J_1) (fun (x : NSA.Obj.El ↑J_2) => ieval r_1) (legal_ieval_const r_1 J_2) (fun (i : NSA.Obj.El ↑J_2) => i) (plot_id J_2))))) a_2)))) (fun (i : NSA.Obj.El ↑J_1) => (fun {G : Scale} {κ : Sig G} {C : HX G κ} {Ω : Obj} [HFinite Ω] [Testable Ω] [Nonempty (NSA.Obj.El Ω)] {V : HX.Obj C} {pos : 0 < dim V} (g : NSA.Obj.El (HPerm Ω)) (X : Ray (room Ω pos)) (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Obj.Flag ((room Ω pos).V (HEquiv.eval g x))) (internalSpace Dyn) (Flag.space C) (fun (i : NSA.Obj.El ↑I) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Flag.instLawSpace) (fun (i : NSA.Obj.El ↑I) (w : NSA.Obj.El (room Ω pos).Ω) => X.val (HEquiv.eval g w)) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (room Ω pos).Ω) (a : Plot x) => @Plot.app J (fun (i : NSA.Obj.El ↑J) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J) (x : NSA.Obj.El (room Ω pos).Ω) => Obj.Flag ((room Ω pos).V x)) (internalSpace Dyn) (Flag.space C) (fun (i : NSA.Obj.El ↑J) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J) (x : NSA.Obj.El (room Ω pos).Ω) => Flag.instLawSpace) (fun (i : NSA.Obj.El ↑J) => X.val) (@Plot.app J (fun (i : NSA.Obj.El ↑J) => Ray (room Ω pos)) (fun (i : NSA.Obj.El ↑J) (x : Ray (room Ω pos)) => (w : NSA.Obj.El (room Ω pos).Ω) → Obj.Flag ((room Ω pos).V w)) (Space.hom (internalSpace Dyn) (Flag.space C)) (Space.hom (internalSpace Dyn) (Flag.space C)) (fun (i : NSA.Obj.El ↑J) => instLawHomInternalSpaceDynSpace) (fun (i : NSA.Obj.El ↑J) (x : Ray (room Ω pos)) => instLawForallHom) (fun (x : NSA.Obj.El ↑J) => val) (legal_val J) (fun (i : NSA.Obj.El ↑J) => X) (@legal_auto (Ray (room Ω pos)) (Space.hom (internalSpace Dyn) (Flag.space C)) instLawHomInternalSpaceDynSpace instAllLegal X J)) (fun (i : NSA.Obj.El ↑J) => HEquiv.eval g (x i)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun
                                                                         (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) =>
                                                                           ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) => ρ.1.1.2) (@legal_auto (NSA.Obj.El (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))) (NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 ≃ ρ.2) (HEquiv Ω Ω) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Ω) Ω) g) J) a))) (x (ieval r i)) (x_1 i)) (@plot_proof J_1 (fun (i : NSA.Obj.El ↑J_1) => Legal fun (w : NSA.Obj.El (room Ω pos).Ω) => (x_1 i).val (HEquiv.eval (x (ieval r i)) w)) fun (i : NSA.Obj.El ↑J_1) => (fun {G : Scale} {κ : Sig G} {C : HX G κ} {Ω : Obj} [HFinite Ω] [Testable Ω] [Nonempty (NSA.Obj.El Ω)] {V : HX.Obj C} {pos : 0 < dim V} (g : NSA.Obj.El (HPerm Ω)) (X : Ray (room Ω pos)) (I : Probe) => @plot_fun I (fun (i : NSA.Obj.El ↑I) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Obj.Flag ((room Ω pos).V (HEquiv.eval g x))) (internalSpace Dyn) (Flag.space C) (fun (i : NSA.Obj.El ↑I) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑I) (x : NSA.Obj.El (room Ω pos).Ω) => Flag.instLawSpace) (fun (i : NSA.Obj.El ↑I) (w : NSA.Obj.El (room Ω pos).Ω) => X.val (HEquiv.eval g w)) fun (J : Probe) (r : NSA.Obj.El (Arr ↑J ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (room Ω pos).Ω) (a : Plot x) => @Plot.app J (fun (i : NSA.Obj.El ↑J) => NSA.Obj.El (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J) (x : NSA.Obj.El (room Ω pos).Ω) => Obj.Flag ((room Ω pos).V x)) (internalSpace Dyn) (Flag.space C) (fun (i : NSA.Obj.El ↑J) => instLawElInternalSpaceDyn (room Ω pos).Ω) (fun (i : NSA.Obj.El ↑J) (x : NSA.Obj.El (room Ω pos).Ω) => Flag.instLawSpace) (fun (i : NSA.Obj.El ↑J) => X.val) (@Plot.app J (fun (i : NSA.Obj.El ↑J) => Ray (room Ω pos)) (fun (i : NSA.Obj.El ↑J) (x : Ray (room Ω pos)) => (w : NSA.Obj.El (room Ω pos).Ω) → Obj.Flag ((room Ω pos).V w)) (Space.hom (internalSpace Dyn) (Flag.space C)) (Space.hom (internalSpace Dyn) (Flag.space C)) (fun (i : NSA.Obj.El ↑J) => instLawHomInternalSpaceDynSpace) (fun (i : NSA.Obj.El ↑J) (x : Ray (room Ω pos)) => instLawForallHom) (fun (x : NSA.Obj.El ↑J) => val) (legal_val J) (fun (i : NSA.Obj.El ↑J) => X) (@legal_auto (Ray (room Ω pos)) (Space.hom (internalSpace Dyn)
  (Flag.space C)) instLawHomInternalSpaceDynSpace instAllLegal X J)) (fun (i : NSA.Obj.El ↑J) => HEquiv.eval g (x i)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) => ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) => ρ.1.1.2) (@legal_auto (NSA.Obj.El (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))) (NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 ≃ ρ.2) (HEquiv Ω Ω) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty Ω) Ω) g) J) a))) (x (ieval r i)) (x_1 i))
theorem pull_val (w) : X.pull g w = X (g w) := rfl

@[simp] theorem pull_self : X.pull 1 = X := by
  (suffices q0 : ∀ (w : NSA.Obj.El Ω), X.val (HEquiv.eval 1 w) = X.val w from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q1 := @id (∀ (w : NSA.Obj.El (room Ω pos).Ω), (pull 1 X).val w = X.val w) q0
      exact pilot_eq _ _ q1)); intro w; rw [HPerm.one_apply]

theorem pull_mul (h) : X.pull (g * h) = (X.pull g).pull h := by
  (suffices q0 : ∀ (w : NSA.Obj.El Ω), X.val (HEquiv.eval (g * h) w) = X.val (HEquiv.eval g (HEquiv.eval h w)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3
      have q1 := @id (∀ (w : NSA.Obj.El (room Ω pos).Ω), (pull (g * h) X).val w = (pull h (pull g X)).val w) q0
      exact pilot_eq _ _ q1)); intro w; rw [HPerm.mul_apply]

@[simp] theorem pull_d2 : (X.pull g).d2 (Y.pull g) = X.d2 Y :=
  room_perm (l := by exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (Plot.app ((room Ω pos).legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a))
    (Plot.app (Plot.app (legal_val J) (legal_auto Y J)) a))) g pos (fun w => (X w).d (Y w)^2)

@[simp] theorem pull_pair : (X.pull g).pair (Y.pull g) = X.pair Y :=
  room_perm (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_pair J) (Plot.app ((room Ω pos).legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app (Plot.app (legal_val J)
    (legal_auto Y J)) a)) g pos (fun w => (X w).pair (Y w))

@[simp] theorem pull_energy : (X.pull g).energy = X.energy :=
  room_perm (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Flag.legal_pair J) (Plot.app ((room Ω pos).legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) (Plot.app (Plot.app (legal_val J)
    (legal_auto X J)) a)) g pos (fun w => (X w).pair (X w))

@[simp] theorem pull_tr : (X.pull g).tr = X.tr :=
  room_perm (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Flag.legal_tr J) (Plot.app ((room Ω pos).legal_V J) a)) (Plot.app (Plot.app (legal_val J) (legal_auto X J)) a)) g pos (fun w => (X w).tr)

end Ray

namespace Ray
variable (X Y : (room Ω pos).Ray)

@[simp] theorem cut_pull (t) : (X.pull g).cut t = (X.cut t).pull g := rfl

@[simp] theorem zero_pull : (0 : (room Ω pos).Ray).pull g = 0 := rfl

@[simp] theorem bend_pull (f) : (X.bend f).pull g = (X.pull g).bend f := rfl

@[simp] theorem add_pull : (X + Y).pull g = X.pull g + Y.pull g := rfl

variable {X Y}

theorem Whole.pull (h : X.Whole p) : (X.pull g).Whole p := by
  obtain ⟨r,n,m,x⟩ := h
  exact ⟨r,n,m,fun w => x (g w)⟩

theorem Near.pull (h : X ≈ᵣ[p] Y) : X.pull g ≈ᵣ[p] Y.pull g := by rwa [Near,pull_d2]

end Ray
end OAI.NumberTheory.RankCircuits.XTR.Lab
