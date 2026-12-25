-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Paint
public import OAI.NumberTheory.EllipticRank.Flux.Stamp

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open Pool Paint Knobs Stamp

variable {r : Pool z} {a : z.Reg} [z.G.Small z.Ω]

abbrev wirePowΩ (a : z.Reg) := Knobs.pi (K := z.knobs) (fun _ : z.Ω => a)

/-- Quote (`Aware`) for noise given by projections of one recipe. -/
def noiseBudget (m : Mill z) (d : r.Paint (wirePowΩ a)) : z.G.R :=
  z.G.res' (ink d.batch
    (opack (fun i => (eval (K := z.knobs) (fun _ => a) i).comp d.out))
    (opack (fun _ => d.lock))) ((aware d.batch _ _ m r d.fine d.allowed).1)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_noiseBudget (m : Mill z) :
    Legal (fun a => noiseBudget (r := r) (a := a) m) := by unfold noiseBudget; (set_option backward.isDefEq.respectTransparency false in
                                                                                rename_i qi1
                                                                                let q6 := internalSpace Dyn
                                                                                let q7 := fun a => Input.Active z a
                                                                                let q12 := internalSpace Dyn
                                                                                let q13 := Space.prod q6 (Space.prod q6 (Space.prod q6 (Space.prod q12 q12)))
                                                                                let q43 := fun (ρ : (_ : PUnit.{1}) × Frame) => Shape ρ.2.g
                                                                                let q44 := fun (ρ : (ρ : Sigma q43) × Shape ρ.1.2.g) => Shape ρ.1.1.2.g
                                                                                have q46 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Frame)))
                                                                                have q113 := fun {q108 : Input.Reg z} [q109 : Scale.Small z.G (Input.Ω z)] (q110 : Mill z) (q111 : Paint r (wirePowΩ q108)) =>
                                                                                  have q112 := (@aware _ q108 _ q111.trap _ (@opack (Input.Ω z) (Input.Map z q111.src q108) (fun (i : NSA.Obj.El (Input.Ω z)) => @Arr.comp
                                                                                  (Input.knobs z) q111.src (Knobs.pi fun (x : NSA.Obj.El (Input.Ω z)) => q108) q108 (@eval (Input.knobs z) (Input.Ω z) (fun x => q108) i) q111.out)) (opack
                                                                                  fun x => q111.lock) q109 q110 _ (@fine z r (wirePowΩ q108) q111) (@allowed z r (wirePowΩ q108) q111) :); (And.left q112 :)
                                                                                exact fun (q1 : Probe) => have q116 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Input.Reg z) (q5 : Plot q4) =>
                                                                                  have q114 : (∀ (q8 : Probe), ∀ (q9 : NSA.Obj.El (NSA.Arr q8.obj q2.obj)), ∀ (q10 : (j : NSA.Obj.El q8.obj) → Paint r (wirePowΩ (q4
                                                                                    (ieval q9 j)))), (Plot q10) → @Plot q8 (fun i => Scale.R z.G) (Space.witness q12) _ (fun (i : NSA.Obj.El q8.obj) => @Scale.res' z.G (@ink z (q4
                                                                                    (ieval q9 i)) ((q10 i).src) ((q10 i).trap) ((q10 i).batch) (@opack (Input.Ω z) (Input.Map z (q10 i).src (q4 (ieval q9 i))) (fun (x37 : NSA.Obj.El
                                                                                    (Input.Ω z)) => @Arr.comp (Input.knobs z) ((q10 i).src) (Knobs.pi fun (x : NSA.Obj.El (Input.Ω z)) => q4 (ieval q9 i)) (q4 (ieval q9 i)) (@eval
                                                                                    (Input.knobs z) (Input.Ω z) (fun x => q4 (ieval q9 i)) x37) ((q10 i).out))) (opack fun x => (q10 i).lock)) ((fun i => q113 m (q10 i)) i))) := (fun
                                                                                  (q8 : Probe) (q9 : NSA.Obj.El (NSA.Arr q8.obj q2.obj)) (q10 : (j : NSA.Obj.El q8.obj) → Paint r (wirePowΩ (q4 (ieval q9 j)))) (q11 : Plot q10) =>
                                                                                  have q14 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q8) (plot_id q8) :); have q15 := (Plot.app (@legal_ink _ qi1 q8) (Plot.app
                                                                                  (Plot.asLegal q5 q8) q14) :); have q16 := (Plot.app (Input.legal_many z q8) (@legal_auto _ _ _ indexAllLegal (Input.Ω z) q8) :); have q18 := (plot_proof (fun
                                                                                  (q17 : NSA.Obj.El q8.obj) => qi1) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ q16 (fun (q17 : NSA.Obj.El q8.obj) => qi1) q18 :); have q26 := (fun (q20 : Probe)
                                                                                  (q21 : NSA.Obj.El (NSA.Arr q20.obj q8.obj)) (q22 : NSA.Obj.El q20.obj → NSA.Obj.El (Input.Ω z)) (q23 : Plot q22) => have q24 := (Plot.app
                                                                                  (@legal_ieval_const q20.obj q8.obj q21 q20) (plot_id q20) :); have q25 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q20) q24 :); (Plot.app
                                                                                  (Plot.asLegal q5 q20) q25 :) :); have q27 := (@plot_fun q8 (fun i => NSA.Obj.El (Input.Ω z)) (fun i x => Input.Reg z) q12 q6 (fun i =>
                                                                                  instLawElInternalSpaceDyn (Input.Ω z)) (fun i x => instLawSubtype q7) (fun i x => q4 (ieval q9 i)) q26 :); let q28 := (fun i => wirePowΩ (q4 (ieval q9 i)) :);
                                                                                  have q29 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_src z r q8) q28 (Plot.app q19 q27) :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_trap z r q8) q28
                                                                                  (Plot.app q19 q27) :); have q31 := (Plot.app (Plot.app q15 (Plot.app q29 q11)) (Plot.app q30 q11) :); have q32 := (@Plot.app _ _ _ _ _ _ _ _
                                                                                  (@legal_batch z r q8) q28 (Plot.app q19 q27) :); have q34 := (fun (q33 : NSA.Obj.El q8.obj) => @Scale.Small.testable _ _ qi1 :); have q35 := (Plot.app
                                                                                  (Input.legal_map z q8) (Plot.app q29 q11) :); have q75 := (fun (q36 : Probe) (q37 : NSA.Obj.El (NSA.Arr q36.obj q8.obj))
                                                                                  (q38 : NSA.Obj.El q36.obj → NSA.Obj.El (Input.Ω z)) (q39 : Plot q38) =>
                                                                                  have q45 : (∀ (q40 : NSA.Obj.El q36.obj), Transfer.Prog.Fits (@Sigma (@Sigma (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun
                                                                                    (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) =>
                                                                                    @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma
                                                                                    (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2) =>
                                                                                    @Shape.Hom ρ.1.1.1.1.2.g ρ.1.1.1.2 ρ.1.1.2) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun
                                                                                    (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) =>
                                                                                    @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma
                                                                                    (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2) =>
                                                                                    @Shape.Hom ρ.1.1.1.1.2.g ρ.1.1.1.2 ρ.1.1.2) => @LinearMap (Grid.𝕜 ρ.1.1.1.1.1.2.g) (Grid.𝕜 ρ.1.1.1.1.1.2.g) (@Pi.semiring ρ.1.1.1.1.1.2.g.C (fun
                                                                                    (a : ρ.1.1.1.1.1.2.g.C) => Int) fun (i : ρ.1.1.1.1.1.2.g.C) => Int.instSemiring) (@Pi.semiring ρ.1.1.1.1.1.2.g.C (fun (a : ρ.1.1.1.1.1.2.g.C) => Int) fun
                                                                                    (i : ρ.1.1.1.1.1.2.g.C) => Int.instSemiring) (@RingHom.id (Grid.𝕜 ρ.1.1.1.1.1.2.g) (@Pi.nonAssocSemiring ρ.1.1.1.1.1.2.g.C (fun (a : ρ.1.1.1.1.1.2.g.C) =>
                                                                                    Int) fun (i : ρ.1.1.1.1.1.2.g.C) => @Semiring.toNonAssocSemiring Int Int.instSemiring)) (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2)
                                                                                    (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.2) (@AddCommGroup.toAddCommMonoid (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2) (@Shape.add ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2))
                                                                                    (@AddCommGroup.toAddCommMonoid (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.2) (@Shape.add ρ.1.1.1.1.1.2.g ρ.1.1.2)) (@Shape.mod ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2)
                                                                                    (@Shape.mod ρ.1.1.1.1.1.2.g ρ.1.1.2)) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma
                                                                                    (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2) fun (ρ : @Sigma
                                                                                    (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) =>
                                                                                    Shape ρ.1.2.g) q44) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2) => @Shape.Hom ρ.1.1.1.1.2.g ρ.1.1.1.2 ρ.1.1.2) => @LinearMap.comp
                                                                                    (Grid.𝕜 ρ.1.1.1.1.1.2.g) (Grid.𝕜 ρ.1.1.1.1.1.2.g) (Grid.𝕜 ρ.1.1.1.1.1.2.g) (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2) (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.2)
                                                                                    (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.2) (@Pi.semiring ρ.1.1.1.1.1.2.g.C (fun (a : ρ.1.1.1.1.1.2.g.C) => Int) fun (i : ρ.1.1.1.1.1.2.g.C) => Int.instSemiring)
                                                                                    (@Pi.semiring ρ.1.1.1.1.1.2.g.C (fun (a : ρ.1.1.1.1.1.2.g.C) => Int) fun (i : ρ.1.1.1.1.1.2.g.C) => Int.instSemiring) (@Pi.semiring ρ.1.1.1.1.1.2.g.C (fun
                                                                                    (a : ρ.1.1.1.1.1.2.g.C) => Int) fun (i : ρ.1.1.1.1.1.2.g.C) => Int.instSemiring) (@AddCommGroup.toAddCommMonoid (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2)
                                                                                    (@Shape.add ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2)) (@AddCommGroup.toAddCommMonoid (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.2) (@Shape.add ρ.1.1.1.1.1.2.g ρ.1.1.1.2))
                                                                                    (@AddCommGroup.toAddCommMonoid (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.2) (@Shape.add ρ.1.1.1.1.1.2.g ρ.1.1.2)) (@Shape.mod ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2)
                                                                                    (@Shape.mod ρ.1.1.1.1.1.2.g ρ.1.1.1.2) (@Shape.mod ρ.1.1.1.1.1.2.g ρ.1.1.2) (@RingHom.id (Grid.𝕜 ρ.1.1.1.1.1.2.g) (@Pi.nonAssocSemiring ρ.1.1.1.1.1.2.g.C
                                                                                    (fun (a : ρ.1.1.1.1.1.2.g.C) => Int) fun (i : ρ.1.1.1.1.1.2.g.C) => @Semiring.toNonAssocSemiring Int Int.instSemiring)) (@RingHom.id
                                                                                    (Grid.𝕜 ρ.1.1.1.1.1.2.g) (@Pi.nonAssocSemiring ρ.1.1.1.1.1.2.g.C (fun (a : ρ.1.1.1.1.1.2.g.C) => Int) fun (i : ρ.1.1.1.1.1.2.g.C) =>
                                                                                    @Semiring.toNonAssocSemiring Int Int.instSemiring)) (@RingHom.id (Grid.𝕜 ρ.1.1.1.1.1.2.g) (@Pi.nonAssocSemiring ρ.1.1.1.1.1.2.g.C (fun
                                                                                    (a : ρ.1.1.1.1.1.2.g.C) => Int) fun (i : ρ.1.1.1.1.1.2.g.C) => @Semiring.toNonAssocSemiring Int Int.instSemiring)) (Input.knobs._proof_2 ρ) ρ.1.2 ρ.2)
                                                                                    (Transfer.Prog.push (@Sigma (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                                    (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma
                                                                                    (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma
                                                                                    (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) fun
                                                                                    (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) =>
                                                                                    Shape ρ.1.2.g) q44) => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2) => @Shape.Hom ρ.1.1.1.1.2.g ρ.1.1.1.2 ρ.1.1.2) (Input.Map z (@src z r (@wirePowΩ z (q4
                                                                                    (@ieval q8.obj q2.obj q9 (@ieval q36.obj q8.obj q37 q40)))) (q10 (@ieval q36.obj q8.obj q37 q40))) (@Knobs.pi (Input.knobs z) (Input.Ω z) fun
                                                                                    (x : NSA.Obj.El (Input.Ω z)) => q4 (@ieval q8.obj q2.obj q9 (@ieval q36.obj q8.obj q37 q40)))) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma
                                                                                    (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44) (fun
                                                                                    (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) =>
                                                                                    Shape ρ.1.2.g) q44) => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2) (Input.Map z (@Knobs.pi (Input.knobs z) (Input.Ω z) fun (x : NSA.Obj.El (Input.Ω z)) => q4
                                                                                    (@ieval q8.obj q2.obj q9 (@ieval q36.obj q8.obj q37 q40))) (q4 (@ieval q8.obj q2.obj q9 (@ieval q36.obj q8.obj q37 q40)))) (Transfer.Prog.push (@Sigma
                                                                                    (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) => Shape ρ.1.2.g) q44
                                                                                    (Input.shapes z) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                                    Frame) q43) => Shape ρ.1.2.g) (Input.shapes z) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Frame) q43 (Input.shapes z)
                                                                                    (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty z.f) (@src z r (@wirePowΩ z (q4 (@ieval q8.obj q2.obj q9
                                                                                    (@ieval q36.obj q8.obj q37 q40)))) (q10 (@ieval q36.obj q8.obj q37 q40))).1) (@Knobs.pi (Input.knobs z) (Input.Ω z) fun (x : NSA.Obj.El (Input.Ω z)) => q4
                                                                                    (@ieval q8.obj q2.obj q9 (@ieval q36.obj q8.obj q37 q40))).1) (q4 (@ieval q8.obj q2.obj q9 (@ieval q36.obj q8.obj q37 q40))).1) (@eval (Input.knobs z)
                                                                                    (Input.Ω z) (fun (x : NSA.Obj.El (Input.Ω z)) => q4 (@ieval q8.obj q2.obj q9 (@ieval q36.obj q8.obj q37 q40))) (q38 q40))) (@out z r (@wirePowΩ z (q4
                                                                                    (@ieval q8.obj q2.obj q9 (@ieval q36.obj q8.obj q37 q40)))) (q10 (@ieval q36.obj q8.obj q37 q40)))) (Input.Map z (@src z r (@wirePowΩ z (q4
                                                                                    (@ieval q8.obj q2.obj q9 (@ieval q36.obj q8.obj q37 q40)))) (q10 (@ieval q36.obj q8.obj q37 q40))) (q4 (@ieval q8.obj q2.obj q9
                                                                                    (@ieval q36.obj q8.obj q37 q40))))) := (fun (q40 : NSA.Obj.El q36.obj) => let q41 := (q4 (ieval q9 (ieval q37 q40)) :); (@Input.knobs._proof_3
                                                                                  ((z : Input) :) ((((q10 (ieval q37 q40)).src) : (Input.Reg z)) :) (((Knobs.pi fun (x : NSA.Obj.El (Input.Ω z)) => q41) : ((Input.knobs z).Wire)) :)
                                                                                  ((q41 : (Input.Reg z)) :) (((@eval (Input.knobs z) (Input.Ω z) (fun x => q41) (q38 q40)) : ((Input.knobs z).Arr (Knobs.pi fun (x : NSA.Obj.El (Input.Ω z)) =>
                                                                                  q41) q41)) :) ((((q10 (ieval q37 q40)).out) : (NSA.Obj.El (Input.Map z (q10 (ieval q37 q40)).src (wirePowΩ q41)))) :) :) :);
                                                                                  have q47 := (@legal_auto _ _ _ q46 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q36 :); have q48 := (Plot.app
                                                                                  (Input.legal_many z q36) (@legal_auto _ _ _ indexAllLegal (Input.Ω z) q36) :); have q50 := (plot_proof (fun (q49 : NSA.Obj.El q36.obj) => qi1) :);
                                                                                  have q51 := (@Plot.app _ _ _ _ _ _ _ _ q48 (fun (q49 : NSA.Obj.El q36.obj) => qi1) q50 :); have q59 := (fun (q52 : Probe) (q53 : NSA.Obj.El
                                                                                  (NSA.Arr q52.obj q36.obj)) (q54 : NSA.Obj.El q52.obj → NSA.Obj.El (Input.Ω z)) (q55 : Plot q54) => have q56 := (Plot.app
                                                                                  (@legal_ieval_const q52.obj q36.obj q53 q52) (plot_id q52) :); have q57 := (Plot.app (@legal_ieval_const q36.obj q8.obj q37 q52) q56 :); have q58 := (Plot.app
                                                                                  (@legal_ieval_const q8.obj q2.obj q9 q52) q57 :); (Plot.app (Plot.asLegal q5 q52) q58 :) :); have q60 := (@plot_fun q36 (fun i => NSA.Obj.El (Input.Ω z))
                                                                                  (fun i x => Input.Reg z) q12 q6 (fun i => instLawElInternalSpaceDyn (Input.Ω z)) (fun i x => instLawSubtype q7) (fun i x => q4 (ieval q9
                                                                                  (ieval q37 i))) q59 :); have q61 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_src z r q36) (fun i => wirePowΩ (q4 (ieval q9 (ieval q37 i)))) (Plot.app q51 q60) :);
                                                                                  have q62 := (Plot.app (@legal_ieval_const q36.obj q8.obj q37 q36) (plot_id q36) :); have q63 := (Plot.app q61 (Plot.app (Plot.asLegal q11 q36) q62) :);
                                                                                  have q64 := (Plot.app q51 q60 :); have q65 := (@plot_val ((q36 : Probe) :) (((fun i => NSA.Obj.El (Input.shapes z)) : (NSA.Obj.El q36.obj → Type 1)) :)
                                                                                  ((q6 : (Space.{2})) :) _ (((fun i => q7) : (NSA.Obj.El q36.obj → NSA.Obj.El (Input.shapes z) → Prop)) :) (((fun (i : NSA.Obj.El q36.obj) => Knobs.pi fun
                                                                                  (x : NSA.Obj.El (Input.Ω z)) => q4 (ieval q9 (ieval q37 i))) : (NSA.Obj.El q36.obj → (Input.knobs z).Wire)) :) q64 :); have q66 := (Transfer.Prog.plot_push _
                                                                                  (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push _ q43 q47 (plot_val q63)) q65 :); have q67 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q36) q62 :);
                                                                                  have q68 := (Transfer.Prog.plot_push _ q44 q66 (plot_val (Plot.app (Plot.asLegal q5 q36) q67)) :); have q69 := (Plot.app (Input.legal_eval z q36)
                                                                                  (@legal_auto _ _ _ indexAllLegal (Input.Ω z) q36) :); have q70 := (@Plot.app _ _ _ _ _ _ _ _ q69 (fun (q49 : NSA.Obj.El q36.obj) => qi1) q50 :);
                                                                                  have q71 := (@Transfer.Prog.plot_push _ _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) (fun (i : NSA.Obj.El q36.obj) => Input.Map z (@Knobs.pi (Input.knobs z) (Input.Ω z)
                                                                                  fun (x : NSA.Obj.El (Input.Ω z)) => q4 (@ieval q8.obj q2.obj q9 (@ieval q36.obj q8.obj q37 i))) (q4 (@ieval q8.obj q2.obj q9
                                                                                  (@ieval q36.obj q8.obj q37 i)))) _ (fun (i : NSA.Obj.El q36.obj) => @eval (Input.knobs z) (Input.Ω z) (fun x => q4 (ieval q9 (ieval q37 i))) (q38 i)) q68
                                                                                  (Plot.app (Plot.app q70 q60) q39) :); have q72 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_out z r q36) (fun i => wirePowΩ (q4 (ieval q9 (ieval q37 i)))) q64 :);
                                                                                  have q73 := (Plot.app q72 (Plot.app (Plot.asLegal q11 q36) q62) :); have q74 := (Transfer.Prog.plot_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q71 q73 :);
                                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q74 :) :); have q76 := (@plot_fun q8 (fun i => NSA.Obj.El (Input.Ω z)) (fun i x => (Input.knobs z).Arr (q10 i).src
                                                                                  (q4 (ieval q9 i))) q12 q12 (fun i => instLawElInternalSpaceDyn (Input.Ω z)) (fun i x => instLawElInternalSpaceDyn (Input.Map z (q10 i).src (q4 (ieval q9 i))))
                                                                                  (fun (i : NSA.Obj.El q8.obj) => fun (x37 : NSA.Obj.El (Input.Ω z)) => @Arr.comp (Input.knobs z) ((q10 i).src) (Knobs.pi fun (x : NSA.Obj.El (Input.Ω z)) => q4
                                                                                  (ieval q9 i)) (q4 (ieval q9 i)) (@eval (Input.knobs z) (Input.Ω z) (fun x => q4 (ieval q9 i)) x37) ((q10 i).out)) q75 :); have q77 := (@plot_opack _ _ _ q34 _
                                                                                  (@legal_auto _ _ _ indexAllLegal (Input.Ω z) q8) (Plot.app q35 (Plot.app (Plot.asLegal q5 q8) q14)) q76 :); have q98 := (fun (q78 : Probe) (q79 : NSA.Obj.El
                                                                                  (NSA.Arr q78.obj q8.obj)) (q80 : NSA.Obj.El q78.obj → NSA.Obj.El (Input.Ω z)) (q81 : Plot q80) => have q82 := (Plot.app (Input.legal_many z q78)
                                                                                  (@legal_auto _ _ _ indexAllLegal (Input.Ω z) q78) :); have q84 := (plot_proof (fun (q83 : NSA.Obj.El q78.obj) => qi1) :);
                                                                                  have q85 := (@Plot.app _ _ _ _ _ _ _ _ q82 (fun (q83 : NSA.Obj.El q78.obj) => qi1) q84 :); have q93 := (fun (q86 : Probe) (q87 : NSA.Obj.El
                                                                                  (NSA.Arr q86.obj q78.obj)) (q88 : NSA.Obj.El q86.obj → NSA.Obj.El (Input.Ω z)) (q89 : Plot q88) => have q90 := (Plot.app
                                                                                  (@legal_ieval_const q86.obj q78.obj q87 q86) (plot_id q86) :); have q91 := (Plot.app (@legal_ieval_const q78.obj q8.obj q79 q86) q90 :); have q92 := (Plot.app
                                                                                  (@legal_ieval_const q8.obj q2.obj q9 q86) q91 :); (Plot.app (Plot.asLegal q5 q86) q92 :) :); have q94 := (@plot_fun q78 (fun i => NSA.Obj.El (Input.Ω z))
                                                                                  (fun i x => Input.Reg z) q12 q6 (fun i => instLawElInternalSpaceDyn (Input.Ω z)) (fun i x => instLawSubtype q7) (fun i x => q4 (ieval q9
                                                                                  (ieval q79 i))) q93 :); have q95 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_lock z r q78) (fun i => wirePowΩ (q4 (ieval q9 (ieval q79 i)))) (Plot.app q85 q94) :);
                                                                                  have q96 := (Plot.app (@legal_ieval_const q78.obj q8.obj q79 q78) (plot_id q78) :); (Plot.app q95 (Plot.app (Plot.asLegal q11 q78) q96) :) :);
                                                                                  have q99 := (@plot_fun q8 (fun i => NSA.Obj.El (Input.Ω z)) (fun i x => NSA.Obj.El (Input.Map z (q10 i).src (q10 i).trap)) q12 q12 (fun i =>
                                                                                  instLawElInternalSpaceDyn (Input.Ω z)) (fun i x => instLawElInternalSpaceDyn (Input.Map z (q10 i).src (q10 i).trap)) (fun i x => (q10 i).lock) q98 :);
                                                                                  have q100 := (@plot_opack _ _ _ q34 _ (@legal_auto _ _ _ indexAllLegal (Input.Ω z) q8) (Plot.app q35 (Plot.app q30 q11)) q99 :); have q101 := (Plot.app
                                                                                  (Plot.app (Plot.app q31 (Plot.app q32 q11)) q77) q100 :); have q106 := (fun (q102 : NSA.Obj.El q8.obj) => have q103 := (@fine z r (wirePowΩ (q4
                                                                                  (ieval q9 q102))) (q10 q102) :); have q104 := (@allowed z r (wirePowΩ (q4 (ieval q9 q102))) (q10 q102) :); have q105 := (@aware _ (q4 (ieval q9 q102)) _
                                                                                  ((q10 q102).trap) _ (@opack (Input.Ω z) (Input.Map z (q10 q102).src (q4 (ieval q9 q102))) (fun (i : NSA.Obj.El (Input.Ω z)) => @Arr.comp (Input.knobs z)
                                                                                  ((q10 q102).src) (Knobs.pi fun (x : NSA.Obj.El (Input.Ω z)) => q4 (ieval q9 q102)) (q4 (ieval q9 q102)) (@eval (Input.knobs z) (Input.Ω z) (fun x => q4
                                                                                  (ieval q9 q102)) i) ((q10 q102).out))) (opack fun x => (q10 q102).lock) qi1 m _ q103 q104 :); (And.left q105 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                                  (@Scale.legal_res' z.G q8) q101) q106 (@plot_proof q8 _ q106) :) :); (@plot_fun q2 (fun i => Paint r (wirePowΩ (q4 i))) (fun i x => Scale.R z.G) q13
                                                                                  (Space.witness q12) (fun i => instLawProdInternalSpaceDyn) (fun i x => Scale.instLawRWitnessInternalSpaceDyn z.G) (fun (i : NSA.Obj.El q2.obj) => fun
                                                                                  (d : Paint r (wirePowΩ (q4 i))) => @Scale.res' z.G (@ink z (q4 i) d.src d.trap d.batch (@opack (Input.Ω z) (Input.Map z d.src (q4 i)) (fun (x21 : NSA.Obj.El
                                                                                  (Input.Ω z)) => @Arr.comp (Input.knobs z) d.src (Knobs.pi fun (x : NSA.Obj.El (Input.Ω z)) => q4 i) (q4 i) (@eval (Input.knobs z) (Input.Ω z) (fun x =>
                                                                                  q4 i) x21) d.out)) (opack fun x => d.lock)) (q113 m d)) q114 :) :);
                                                                                  (@plot_fun q1 (fun i => Input.Reg z) (fun i x => Paint r (wirePowΩ x) → Scale.R z.G) q6 (Space.hom q13 (Space.witness q12)) (fun i => instLawSubtype q7)
                                                                                     (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) => fun (a : Input.Reg z) => fun (d : Paint r (wirePowΩ a)) => @Scale.res' z.G
                                                                                     (@ink z a d.src d.trap d.batch (@opack (Input.Ω z) (Input.Map z d.src a) (fun (x18 : NSA.Obj.El (Input.Ω z)) => @Arr.comp (Input.knobs z) d.src (Knobs.pi
                                                                                     fun (x : NSA.Obj.El (Input.Ω z)) => a) a (@eval (Input.knobs z) (Input.Ω z) (fun x => a) x18) d.out)) (opack fun x => d.lock)) (q113 m d)) q116 :))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem noiseBudget_aware (m : Mill z) (d : r.Paint (wirePowΩ a)) :
    Aware m (fun i => (d.read m).image (eval (K := z.knobs) (fun _ => a) i))
      (noiseBudget m d) := by
  unfold noiseBudget Scale.res'
  convert (aware d.batch
    (opack (fun i => (eval (K := z.knobs) (fun _ => a) i).comp d.out))
    (opack (fun _ => d.lock)) m r d.fine d.allowed).2 using 1
  funext i
  refine @Eq.mpr.{0}
           (@Eq.{2}
             (@Zone z.G (Input.sig z)
               (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                 (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                   (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
               a)
             (@Zone.image z.G (Input.sig z)
               (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                 (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                   (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
               (@wirePowΩ z a) a (@Paint.read z r (@wirePowΩ z a) d m)
               (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i))
             (@mist z a (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
               (@batch z r (@wirePowΩ z a) d)
               (@opack.{0, 0} (Input.Ω z) (Input.Map z (@src z r (@wirePowΩ z a) d) a) fun i =>
                 @Arr.comp (Input.knobs z) (@src z r (@wirePowΩ z a) d)
                   (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                   (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i) (@out z r (@wirePowΩ z a) d))
               (@opack.{0, 0} (Input.Ω z)
                 (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)) fun x =>
                 @lock z r (@wirePowΩ z a) d)
               m i))
           (@Eq.{2}
             (@Zone z.G (Input.sig z)
               (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                 (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                   (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
               a)
             (@Zone.image z.G (Input.sig z)
               (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                 (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                   (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
               (@wirePowΩ z a) a (@Paint.read z r (@wirePowΩ z a) d m)
               (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i))
             (@Zone.image z.G (Input.sig z)
               (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                 (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                   (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
               (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
               (@Zone.image z.G (Input.sig z)
                 (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                   (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                     (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                 (@src z r (@wirePowΩ z a) d) (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a)
                 (@Zone.ker z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                   (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                   (@lock z r (@wirePowΩ z a) d))
                 (@out z r (@wirePowΩ z a) d))
               (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i)))
           (@_root_.id.{0}
             (@Eq.{1} Prop
               (@Eq.{2}
                 (@Zone z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   a)
                 (@Zone.image z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   (@wirePowΩ z a) a (@Paint.read z r (@wirePowΩ z a) d m)
                   (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i))
                 (@mist z a (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                   (@batch z r (@wirePowΩ z a) d)
                   (@opack.{0, 0} (Input.Ω z) (Input.Map z (@src z r (@wirePowΩ z a) d) a) fun i =>
                     @Arr.comp (Input.knobs z) (@src z r (@wirePowΩ z a) d)
                       (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                       (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i) (@out z r (@wirePowΩ z a) d))
                   (@opack.{0, 0} (Input.Ω z)
                     (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)) fun x =>
                     @lock z r (@wirePowΩ z a) d)
                   m i))
               (@Eq.{2}
                 (@Zone z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   a)
                 (@Zone.image z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   (@wirePowΩ z a) a (@Paint.read z r (@wirePowΩ z a) d m)
                   (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i))
                 (@Zone.image z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                   (@Zone.image z.G (Input.sig z)
                     (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                       (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                         (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                     (@src z r (@wirePowΩ z a) d) (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a)
                     (@Zone.ker z.G (Input.sig z)
                       (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                         (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                           (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                       (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                       (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                       (@lock z r (@wirePowΩ z a) d))
                     (@out z r (@wirePowΩ z a) d))
                   (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i))))
             (@congrArg.{2, 1}
               (@Zone z.G (Input.sig z)
                 (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                   (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                     (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                 a)
               Prop
               (@mist z a (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                 (@batch z r (@wirePowΩ z a) d)
                 (@opack.{0, 0} (Input.Ω z) (Input.Map z (@src z r (@wirePowΩ z a) d) a) fun i =>
                   @Arr.comp (Input.knobs z) (@src z r (@wirePowΩ z a) d)
                     (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                     (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i) (@out z r (@wirePowΩ z a) d))
                 (@opack.{0, 0} (Input.Ω z)
                   (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)) fun x =>
                   @lock z r (@wirePowΩ z a) d)
                 m i)
               (@Zone.image z.G (Input.sig z)
                 (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                   (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                     (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                 (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                 (@Zone.image z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   (@src z r (@wirePowΩ z a) d) (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a)
                   (@Zone.ker z.G (Input.sig z)
                     (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                       (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                         (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                     (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                     (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                     (@lock z r (@wirePowΩ z a) d))
                   (@out z r (@wirePowΩ z a) d))
                 (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i))
               (@Eq.{2}
                 (@Zone z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   a)
                 (@Zone.image z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   (@wirePowΩ z a) a (@Paint.read z r (@wirePowΩ z a) d m)
                   (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i)))
               (@Eq.trans.{2}
                 (@Zone z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   a)
                 (@Zone.image z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   (@src z r (@wirePowΩ z a) d) a
                   (@Zone.ker z.G (Input.sig z)
                     (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                       (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                         (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                     (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                     (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                     (@ieval.{0, 0} (Input.Ω z)
                       (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d))
                       (@opack.{0, 0} (Input.Ω z)
                         (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)) fun x =>
                         @lock z r (@wirePowΩ z a) d)
                       i))
                   (@ieval.{0, 0} (Input.Ω z) (Input.Map z (@src z r (@wirePowΩ z a) d) a)
                     (@opack.{0, 0} (Input.Ω z) (Input.Map z (@src z r (@wirePowΩ z a) d) a) fun i =>
                       @Arr.comp (Input.knobs z) (@src z r (@wirePowΩ z a) d)
                         (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                         (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i) (@out z r (@wirePowΩ z a) d))
                     i))
                 (@Zone.image z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   (@src z r (@wirePowΩ z a) d) a
                   (@Zone.ker z.G (Input.sig z)
                     (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                       (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                         (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                     (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                     (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                     (@lock z r (@wirePowΩ z a) d))
                   (@Arr.comp (Input.knobs z) (@src z r (@wirePowΩ z a) d)
                     (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                     (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i) (@out z r (@wirePowΩ z a) d)))
                 (@Zone.image z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                   (@Zone.image z.G (Input.sig z)
                     (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                       (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                         (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                     (@src z r (@wirePowΩ z a) d) (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a)
                     (@Zone.ker z.G (Input.sig z)
                       (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                         (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                           (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                       (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                       (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                       (@lock z r (@wirePowΩ z a) d))
                     (@out z r (@wirePowΩ z a) d))
                   (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i))
                 (@congr.{1, 2} (NSA.Obj.El.{0} (Input.Map z (@src z r (@wirePowΩ z a) d) a))
                   (@Zone z.G (Input.sig z)
                     (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                       (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                         (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                     a)
                   (@Zone.image z.G (Input.sig z)
                     (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                       (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                         (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                     (@src z r (@wirePowΩ z a) d) a
                     (@Zone.ker z.G (Input.sig z)
                       (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                         (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                           (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                       (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                       (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                       (@ieval.{0, 0} (Input.Ω z)
                         (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d))
                         (@opack.{0, 0} (Input.Ω z)
                           (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)) fun x =>
                           @lock z r (@wirePowΩ z a) d)
                         i)))
                   (@Zone.image z.G (Input.sig z)
                     (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                       (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                         (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                     (@src z r (@wirePowΩ z a) d) a
                     (@Zone.ker z.G (Input.sig z)
                       (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                         (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                           (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                       (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                       (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                       (@lock z r (@wirePowΩ z a) d)))
                   (@ieval.{0, 0} (Input.Ω z) (Input.Map z (@src z r (@wirePowΩ z a) d) a)
                     (@opack.{0, 0} (Input.Ω z) (Input.Map z (@src z r (@wirePowΩ z a) d) a) fun i =>
                       @Arr.comp (Input.knobs z) (@src z r (@wirePowΩ z a) d)
                         (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                         (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i) (@out z r (@wirePowΩ z a) d))
                     i)
                   (@Arr.comp (Input.knobs z) (@src z r (@wirePowΩ z a) d)
                     (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                     (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i) (@out z r (@wirePowΩ z a) d))
                   (@congrArg.{2, 2}
                     (@Zone z.G (Input.sig z)
                       (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                         (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                           (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                       (@src z r (@wirePowΩ z a) d))
                     ((@Sig.toKnobs z.G (Input.sig z)).Arr (@src z r (@wirePowΩ z a) d) a →
                       @Zone z.G (Input.sig z)
                         (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                           (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                             (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                         a)
                     (@Zone.ker z.G (Input.sig z)
                       (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                         (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                           (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                       (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                       (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                       (@ieval.{0, 0} (Input.Ω z)
                         (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d))
                         (@opack.{0, 0} (Input.Ω z)
                           (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)) fun x =>
                           @lock z r (@wirePowΩ z a) d)
                         i))
                     (@Zone.ker z.G (Input.sig z)
                       (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                         (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                           (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                       (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                       (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                       (@lock z r (@wirePowΩ z a) d))
                     (@Zone.image z.G (Input.sig z)
                       (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                         (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                           (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                       (@src z r (@wirePowΩ z a) d) a)
                     (@congrArg.{1, 2}
                       (NSA.Obj.El.{0}
                         (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)))
                       (@Zone z.G (Input.sig z)
                         (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                           (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                             (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                         (@src z r (@wirePowΩ z a) d))
                       (@ieval.{0, 0} (Input.Ω z)
                         (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d))
                         (@opack.{0, 0} (Input.Ω z)
                           (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)) fun x =>
                           @lock z r (@wirePowΩ z a) d)
                         i)
                       (@lock z r (@wirePowΩ z a) d)
                       (@Zone.ker z.G (Input.sig z)
                         (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                           (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                             (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                         (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                         (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d)))
                       (@opack_apply.{0, 0} (Input.Ω z)
                         (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d))
                         (@Scale.Small.testable.{0} z.G (Input.Ω z) ‹Scale.Small.{0} z.G (Input.Ω z)›)
                         (fun x => @lock z r (@wirePowΩ z a) d)
                         (fun I =>
                           @plot_fun.{1, 0, 1, 1} I (fun i => NSA.Obj.El.{0} (Input.Ω z))
                             (fun i x =>
                               NSA.Obj.El.{0}
                                 (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)))
                             (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0})
                             (fun i => instLawElInternalSpaceDyn.{0} (Input.Ω z))
                             (fun i x =>
                               instLawElInternalSpaceDyn.{0}
                                 (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)))
                             (fun i x => @lock z r (@wirePowΩ z a) d) fun J r_1 x a_1 =>
                             @legal_auto.{1, 1}
                               (NSA.Obj.El.{0}
                                 (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)))
                               (internalSpace.{1} Dyn.{0})
                               (instLawElInternalSpaceDyn.{0}
                                 (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)))
                               (instAllLegalEl.{0}
                                 (Input.Map z (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)))
                               (@lock z r (@wirePowΩ z a) d) J)
                         i)))
                   (@opack_apply.{0, 0} (Input.Ω z) (Input.Map z (@src z r (@wirePowΩ z a) d) a)
                     (@Scale.Small.testable.{0} z.G (Input.Ω z) ‹Scale.Small.{0} z.G (Input.Ω z)›)
                     (fun i =>
                       @Arr.comp (Input.knobs z) (@src z r (@wirePowΩ z a) d)
                         (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                         (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i) (@out z r (@wirePowΩ z a) d))
                     (fun I =>
                       @plot_fun.{1, 0, 1, 1} I (fun i => NSA.Obj.El.{0} (Input.Ω z))
                         (fun i x => (Input.knobs z).Arr (@src z r (@wirePowΩ z a) d) a)
                         (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0})
                         (fun i => instLawElInternalSpaceDyn.{0} (Input.Ω z))
                         (fun i x =>
                           instLawElInternalSpaceDyn.{0} (Input.Map z (@src z r (@wirePowΩ z a) d) a))
                         (fun i i_1 =>
                           @Arr.comp (Input.knobs z) (@src z r (@wirePowΩ z a) d)
                             (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                             (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i_1)
                             (@out z r (@wirePowΩ z a) d))
                         fun J r_1 x a_1 =>
                         @Transfer.Prog.plot_read.{2, 0} J
                           (@Sigma.{2, 0}
                             (@Sigma.{2, 0}
                               (@Sigma.{2, 1}
                                 (@Sigma.{2, 1}
                                   (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                     Shape ρ.2.g)
                                   fun ρ => Shape ρ.1.2.g)
                                 fun ρ => Shape ρ.1.1.2.g)
                               fun ρ => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2)
                             fun ρ => @Shape.Hom ρ.1.1.1.1.2.g ρ.1.1.1.2 ρ.1.1.2)
                           (fun ρ =>
                             @LinearMap.{0, 0, 0, 0} (Grid.𝕜 ρ.1.1.1.1.1.2.g) (Grid.𝕜 ρ.1.1.1.1.1.2.g)
                               (@Pi.semiring.{0, 0} ρ.1.1.1.1.1.2.g.C (fun a => Int) fun i =>
                                 Int.instSemiring)
                               (@Pi.semiring.{0, 0} ρ.1.1.1.1.1.2.g.C (fun a => Int) fun i =>
                                 Int.instSemiring)
                               (@RingHom.id.{0} (Grid.𝕜 ρ.1.1.1.1.1.2.g)
                                 (@Pi.nonAssocSemiring.{0, 0} ρ.1.1.1.1.1.2.g.C (fun a => Int) fun i =>
                                   @Semiring.toNonAssocSemiring.{0} Int Int.instSemiring))
                               (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2) (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.2)
                               (@AddCommGroup.toAddCommMonoid.{0} (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2)
                                 (@Shape.add ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2))
                               (@AddCommGroup.toAddCommMonoid.{0} (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.2)
                                 (@Shape.add ρ.1.1.1.1.1.2.g ρ.1.1.2))
                               (@Shape.mod ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2) (@Shape.mod ρ.1.1.1.1.1.2.g ρ.1.1.2))
                           (fun ρ =>
                             @LinearMap.comp.{0, 0, 0, 0, 0, 0} (Grid.𝕜 ρ.1.1.1.1.1.2.g)
                               (Grid.𝕜 ρ.1.1.1.1.1.2.g) (Grid.𝕜 ρ.1.1.1.1.1.2.g)
                               (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2)
                               (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.2) (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.2)
                               (@Pi.semiring.{0, 0} ρ.1.1.1.1.1.2.g.C (fun a => Int) fun i =>
                                 Int.instSemiring)
                               (@Pi.semiring.{0, 0} ρ.1.1.1.1.1.2.g.C (fun a => Int) fun i =>
                                 Int.instSemiring)
                               (@Pi.semiring.{0, 0} ρ.1.1.1.1.1.2.g.C (fun a => Int) fun i =>
                                 Int.instSemiring)
                               (@AddCommGroup.toAddCommMonoid.{0} (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2)
                                 (@Shape.add ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2))
                               (@AddCommGroup.toAddCommMonoid.{0} (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.1.2)
                                 (@Shape.add ρ.1.1.1.1.1.2.g ρ.1.1.1.2))
                               (@AddCommGroup.toAddCommMonoid.{0} (@Shape.Sig ρ.1.1.1.1.1.2.g ρ.1.1.2)
                                 (@Shape.add ρ.1.1.1.1.1.2.g ρ.1.1.2))
                               (@Shape.mod ρ.1.1.1.1.1.2.g ρ.1.1.1.1.2)
                               (@Shape.mod ρ.1.1.1.1.1.2.g ρ.1.1.1.2) (@Shape.mod ρ.1.1.1.1.1.2.g ρ.1.1.2)
                               (@RingHom.id.{0} (Grid.𝕜 ρ.1.1.1.1.1.2.g)
                                 (@Pi.nonAssocSemiring.{0, 0} ρ.1.1.1.1.1.2.g.C (fun a => Int) fun i =>
                                   @Semiring.toNonAssocSemiring.{0} Int Int.instSemiring))
                               (@RingHom.id.{0} (Grid.𝕜 ρ.1.1.1.1.1.2.g)
                                 (@Pi.nonAssocSemiring.{0, 0} ρ.1.1.1.1.1.2.g.C (fun a => Int) fun i =>
                                   @Semiring.toNonAssocSemiring.{0} Int Int.instSemiring))
                               (@RingHom.id.{0} (Grid.𝕜 ρ.1.1.1.1.1.2.g)
                                 (@Pi.nonAssocSemiring.{0, 0} ρ.1.1.1.1.1.2.g.C (fun a => Int) fun i =>
                                   @Semiring.toNonAssocSemiring.{0} Int Int.instSemiring))
                               (Input.knobs._proof_2 ρ) ρ.1.2 ρ.2)
                           (fun i =>
                             Transfer.Prog.push.{2, 0}
                               (@Sigma.{2, 0}
                                 (@Sigma.{2, 1}
                                   (@Sigma.{2, 1}
                                     (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                       Shape ρ.2.g)
                                     fun ρ => Shape ρ.1.2.g)
                                   fun ρ => Shape ρ.1.1.2.g)
                                 fun ρ => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2)
                               (fun ρ => @Shape.Hom ρ.1.1.1.1.2.g ρ.1.1.1.2 ρ.1.1.2)
                               (Input.Map z (@src z r (@wirePowΩ z a) d)
                                 (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a))
                               (Transfer.Prog.push.{2, 0}
                                 (@Sigma.{2, 1}
                                   (@Sigma.{2, 1}
                                     (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                       Shape ρ.2.g)
                                     fun ρ => Shape ρ.1.2.g)
                                   fun ρ => Shape ρ.1.1.2.g)
                                 (fun ρ => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2)
                                 (Input.Map z (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a)
                                 (Transfer.Prog.push.{2, 1}
                                   (@Sigma.{2, 1}
                                     (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                       Shape ρ.2.g)
                                     fun ρ => Shape ρ.1.2.g)
                                   (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z)
                                   (Transfer.Prog.push.{2, 1}
                                     (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                       Shape ρ.2.g)
                                     (fun ρ => Shape ρ.1.2.g) (Input.shapes z)
                                     (Transfer.Prog.push.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame)
                                       (fun ρ => Shape ρ.2.g) (Input.shapes z)
                                       (Transfer.Prog.push.{0, 2} PUnit.{1} (fun ρ => Frame)
                                         (fixed.{2} Frame) Transfer.Prog.empty z.2)
                                       (@src z r (@wirePowΩ z a) d).1)
                                     (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a).1)
                                   a.1)
                                 (@eval (Input.knobs z) (Input.Ω z) (fun x => a) (x i)))
                               (@out z r (@wirePowΩ z a) d))
                           (fun i => Input.Map z (@src z r (@wirePowΩ z a) d) a)
                           (fun i =>
                             @Input.knobs._proof_3 z (@src z r (@wirePowΩ z a) d)
                               (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                               (@eval (Input.knobs z) (Input.Ω z) (fun x => a) (x i))
                               (@out z r (@wirePowΩ z a) d))
                           (@Transfer.Prog.plot_push.{2, 0} J
                             (@Sigma.{2, 0}
                               (@Sigma.{2, 1}
                                 (@Sigma.{2, 1}
                                   (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                     Shape ρ.2.g)
                                   fun ρ => Shape ρ.1.2.g)
                                 fun ρ => Shape ρ.1.1.2.g)
                               fun ρ => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2)
                             (fun ρ => @Shape.Hom ρ.1.1.1.1.2.g ρ.1.1.1.2 ρ.1.1.2)
                             (fun i =>
                               Input.Map z (@src z r (@wirePowΩ z a) d)
                                 (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a))
                             (fun i =>
                               Transfer.Prog.push.{2, 0}
                                 (@Sigma.{2, 1}
                                   (@Sigma.{2, 1}
                                     (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                       Shape ρ.2.g)
                                     fun ρ => Shape ρ.1.2.g)
                                   fun ρ => Shape ρ.1.1.2.g)
                                 (fun ρ => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2)
                                 (Input.Map z (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a)
                                 (Transfer.Prog.push.{2, 1}
                                   (@Sigma.{2, 1}
                                     (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                       Shape ρ.2.g)
                                     fun ρ => Shape ρ.1.2.g)
                                   (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z)
                                   (Transfer.Prog.push.{2, 1}
                                     (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                       Shape ρ.2.g)
                                     (fun ρ => Shape ρ.1.2.g) (Input.shapes z)
                                     (Transfer.Prog.push.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame)
                                       (fun ρ => Shape ρ.2.g) (Input.shapes z)
                                       (Transfer.Prog.push.{0, 2} PUnit.{1} (fun ρ => Frame)
                                         (fixed.{2} Frame) Transfer.Prog.empty z.2)
                                       (@src z r (@wirePowΩ z a) d).1)
                                     (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a).1)
                                   a.1)
                                 (@eval (Input.knobs z) (Input.Ω z) (fun x => a) (x i)))
                             (fun i => @out z r (@wirePowΩ z a) d)
                             (@Transfer.Prog.plot_push.{2, 0} J
                               (@Sigma.{2, 1}
                                 (@Sigma.{2, 1}
                                   (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                     Shape ρ.2.g)
                                   fun ρ => Shape ρ.1.2.g)
                                 fun ρ => Shape ρ.1.1.2.g)
                               (fun ρ => @Shape.Hom ρ.1.1.1.2.g ρ.1.2 ρ.2)
                               (fun i => Input.Map z (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a)
                               (fun i =>
                                 Transfer.Prog.push.{2, 1}
                                   (@Sigma.{2, 1}
                                     (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                       Shape ρ.2.g)
                                     fun ρ => Shape ρ.1.2.g)
                                   (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z)
                                   (Transfer.Prog.push.{2, 1}
                                     (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                       Shape ρ.2.g)
                                     (fun ρ => Shape ρ.1.2.g) (Input.shapes z)
                                     (Transfer.Prog.push.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame)
                                       (fun ρ => Shape ρ.2.g) (Input.shapes z)
                                       (Transfer.Prog.push.{0, 2} PUnit.{1} (fun ρ => Frame)
                                         (fixed.{2} Frame) Transfer.Prog.empty z.2)
                                       (@src z r (@wirePowΩ z a) d).1)
                                     (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a).1)
                                   a.1)
                               (fun i => @eval (Input.knobs z) (Input.Ω z) (fun x => a) (x i))
                               (@legal_auto.{3, 3}
                                 (NSA.Obj.El.{2}
                                   (fixed.{2}
                                     (Option.{2}
                                       (@Sigma.{2, 1}
                                         (@Sigma.{2, 1}
                                           (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                             Shape ρ.2.g)
                                           fun ρ => Shape ρ.1.2.g)
                                         fun ρ => Shape ρ.1.1.2.g))))
                                 (internalSpace.{3} Dyn.{2})
                                 (instLawElInternalSpaceDyn.{2}
                                   (fixed.{2}
                                     (Option.{2}
                                       (@Sigma.{2, 1}
                                         (@Sigma.{2, 1}
                                           (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                             Shape ρ.2.g)
                                           fun ρ => Shape ρ.1.2.g)
                                         fun ρ => Shape ρ.1.1.2.g))))
                                 (instAllLegalEl.{2}
                                   (fixed.{2}
                                     (Option.{2}
                                       (@Sigma.{2, 1}
                                         (@Sigma.{2, 1}
                                           (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                             Shape ρ.2.g)
                                           fun ρ => Shape ρ.1.2.g)
                                         fun ρ => Shape ρ.1.1.2.g))))
                                 (Transfer.Prog.push.{2, 1}
                                   (@Sigma.{2, 1}
                                     (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                       Shape ρ.2.g)
                                     fun ρ => Shape ρ.1.2.g)
                                   (fun ρ => Shape ρ.1.1.2.g) (Input.shapes z)
                                   (Transfer.Prog.push.{2, 1}
                                     (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame) fun ρ =>
                                       Shape ρ.2.g)
                                     (fun ρ => Shape ρ.1.2.g) (Input.shapes z)
                                     (Transfer.Prog.push.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun ρ => Frame)
                                       (fun ρ => Shape ρ.2.g) (Input.shapes z)
                                       (Transfer.Prog.push.{0, 2} PUnit.{1} (fun ρ => Frame)
                                         (fixed.{2} Frame) Transfer.Prog.empty z.2)
                                       (@src z r (@wirePowΩ z a) d).1)
                                     (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a).1)
                                   a.1)
                                 J)
                               (@Plot.app.{1, 0, 1, 1} J (fun i => NSA.Obj.El.{0} (Input.Ω z))
                                 (fun i x =>
                                   NSA.Obj.El.{0} (Input.Map z (@Input.many z (Input.Ω z) fun x => a) a))
                                 (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0})
                                 (fun i => instLawElInternalSpaceDyn.{0} (Input.Ω z))
                                 (fun i x =>
                                   instLawElInternalSpaceDyn.{0}
                                     (Input.Map z (@Input.many z (Input.Ω z) fun x => a) a))
                                 (fun i => @Input.eval z (Input.Ω z) fun x => a)
                                 (@Plot.app.{2, 0, 2, 1} J
                                   (fun i => NSA.Obj.El.{0} (Input.Ω z) → Input.Reg z)
                                   (fun i x =>
                                     (i : NSA.Obj.El.{0} (Input.Ω z)) →
                                       NSA.Obj.El.{0} (Input.Map z (@Input.many z (Input.Ω z) x) (x i)))
                                   (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0}) (internalSpace.{2} Dyn.{1}))
                                   (Space.hom.{1, 1} (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0}))
                                   (fun i =>
                                     @instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} (Input.Ω z))
                                       (fun a => Input.Reg z) (internalSpace.{1} Dyn.{0})
                                       (internalSpace.{2} Dyn.{1})
                                       (instLawElInternalSpaceDyn.{0} (Input.Ω z)) fun x =>
                                       @instLawSubtype.{2, 2} (NSA.Obj.El.{1} (Input.shapes z))
                                         (internalSpace.{2} Dyn.{1})
                                         (instLawElInternalSpaceDyn.{1} (Input.shapes z)) fun a =>
                                         Input.Active z a)
                                   (fun i x =>
                                     @instLawForallHom.{1, 0, 1, 1} (NSA.Obj.El.{0} (Input.Ω z))
                                       (fun i =>
                                         NSA.Obj.El.{0} (Input.Map z (@Input.many z (Input.Ω z) x) (x i)))
                                       (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0})
                                       (instLawElInternalSpaceDyn.{0} (Input.Ω z)) fun x_1 =>
                                       instLawElInternalSpaceDyn.{0}
                                         (Input.Map z (@Input.many z (Input.Ω z) x) (x x_1)))
                                   (fun i => @Input.eval z (Input.Ω z))
                                   (@Plot.app.{0, 1, 0, 2} J (fun i => Scale.Small.{0} z.G (Input.Ω z))
                                     (fun i x =>
                                       (w : NSA.Obj.El.{0} (Input.Ω z) → Input.Reg z) →
                                         (i : NSA.Obj.El.{0} (Input.Ω z)) →
                                           NSA.Obj.El.{0} (Input.Map z (@Input.many z (Input.Ω z) w) (w i)))
                                     (trivialSpace.{0} Unit)
                                     (Space.hom.{2, 1}
                                       (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0})
                                         (internalSpace.{2} Dyn.{1}))
                                       (Space.hom.{1, 1} (internalSpace.{1} Dyn.{0})
                                         (internalSpace.{1} Dyn.{0})))
                                     (fun i => instLawTrivialSpaceUnit (Scale.Small.{0} z.G (Input.Ω z)))
                                     (fun i x =>
                                       @instLawForallHom.{2, 0, 2, 1}
                                         (NSA.Obj.El.{0} (Input.Ω z) → Input.Reg z)
                                         (fun w =>
                                           (i : NSA.Obj.El.{0} (Input.Ω z)) →
                                             NSA.Obj.El.{0}
                                               (Input.Map z (@Input.many z (Input.Ω z) w) (w i)))
                                         (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0})
                                           (internalSpace.{2} Dyn.{1}))
                                         (Space.hom.{1, 1} (internalSpace.{1} Dyn.{0})
                                           (internalSpace.{1} Dyn.{0}))
                                         (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} (Input.Ω z))
                                           (fun a => Input.Reg z) (internalSpace.{1} Dyn.{0})
                                           (internalSpace.{2} Dyn.{1})
                                           (instLawElInternalSpaceDyn.{0} (Input.Ω z)) fun x =>
                                           @instLawSubtype.{2, 2} (NSA.Obj.El.{1} (Input.shapes z))
                                             (internalSpace.{2} Dyn.{1})
                                             (instLawElInternalSpaceDyn.{1} (Input.shapes z)) fun a =>
                                             Input.Active z a)
                                         fun x =>
                                         @instLawForallHom.{1, 0, 1, 1} (NSA.Obj.El.{0} (Input.Ω z))
                                           (fun i =>
                                             NSA.Obj.El.{0}
                                               (Input.Map z (@Input.many z (Input.Ω z) x) (x i)))
                                           (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0})
                                           (instLawElInternalSpaceDyn.{0} (Input.Ω z)) fun x_1 =>
                                           instLawElInternalSpaceDyn.{0}
                                             (Input.Map z (@Input.many z (Input.Ω z) x) (x x_1)))
                                     (fun i [Scale.Small.{0} z.G (Input.Ω z)] => @Input.eval z (Input.Ω z))
                                     (@Plot.app.{2, 1, 2, 2} J (fun i => Obj.{0})
                                       (fun i x =>
                                         [Scale.Small.{0} z.G x] →
                                           (w : NSA.Obj.El.{0} x → Input.Reg z) →
                                             (i : NSA.Obj.El.{0} x) →
                                               NSA.Obj.El.{0} (Input.Map z (@Input.many z x w) (w i)))
                                       (internalSpace.{2} Dyn.{1})
                                       (Space.hom.{0, 2} (trivialSpace.{0} Unit)
                                         (Space.hom.{2, 1}
                                           (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0})
                                             (internalSpace.{2} Dyn.{1}))
                                           (Space.hom.{1, 1} (internalSpace.{1} Dyn.{0})
                                             (internalSpace.{1} Dyn.{0}))))
                                       (fun i => indexLaw)
                                       (fun i x =>
                                         @instLawForallHom.{0, 1, 0, 2} (Scale.Small.{0} z.G x)
                                           (fun inst =>
                                             (w : NSA.Obj.El.{0} x → Input.Reg z) →
                                               (i : NSA.Obj.El.{0} x) →
                                                 NSA.Obj.El.{0} (Input.Map z (@Input.many z x w) (w i)))
                                           (trivialSpace.{0} Unit)
                                           (Space.hom.{2, 1}
                                             (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0})
                                               (internalSpace.{2} Dyn.{1}))
                                             (Space.hom.{1, 1} (internalSpace.{1} Dyn.{0})
                                               (internalSpace.{1} Dyn.{0})))
                                           (instLawTrivialSpaceUnit (Scale.Small.{0} z.G x)) fun x_1 =>
                                           (fun x =>
                                               @instLawForallHom.{2, 0, 2, 1}
                                                 (NSA.Obj.El.{0} x → Input.Reg z)
                                                 (fun w =>
                                                   (i : NSA.Obj.El.{0} x) →
                                                     NSA.Obj.El.{0} (Input.Map z (@Input.many z x w) (w i)))
                                                 (Space.hom.{1, 2} (internalSpace.{1} Dyn.{0})
                                                   (internalSpace.{2} Dyn.{1}))
                                                 (Space.hom.{1, 1} (internalSpace.{1} Dyn.{0})
                                                   (internalSpace.{1} Dyn.{0}))
                                                 (@instLawForallHom.{1, 1, 1, 2} (NSA.Obj.El.{0} x)
                                                   (fun a => Input.Reg z) (internalSpace.{1} Dyn.{0})
                                                   (internalSpace.{2} Dyn.{1})
                                                   (instLawElInternalSpaceDyn.{0} x) fun x =>
                                                   @instLawSubtype.{2, 2} (NSA.Obj.El.{1} (Input.shapes z))
                                                     (internalSpace.{2} Dyn.{1})
                                                     (instLawElInternalSpaceDyn.{1} (Input.shapes z))
                                                     fun a => Input.Active z a)
                                                 fun x_2 =>
                                                 @instLawForallHom.{1, 0, 1, 1} (NSA.Obj.El.{0} x)
                                                   (fun i =>
                                                     NSA.Obj.El.{0}
                                                       (Input.Map z (@Input.many z x x_2) (x_2 i)))
                                                   (internalSpace.{1} Dyn.{0}) (internalSpace.{1} Dyn.{0})
                                                   (instLawElInternalSpaceDyn.{0} x) fun x_3 =>
                                                   instLawElInternalSpaceDyn.{0}
                                                     (Input.Map z (@Input.many z x x_2) (x_2 x_3)))
                                             x)
                                       (fun x I [Scale.Small.{0} z.G I] => @Input.eval z I)
                                       (Input.legal_eval z J) (fun i => Input.Ω z)
                                       (@legal_auto.{2, 2}
                                         (NSA.Obj.El.{1} (@GermKit.U.standard.{2} (Type 1) Type))
                                         (internalSpace.{2} Dyn.{1}) indexLaw indexAllLegal (Input.Ω z) J))
                                     (fun i => ‹Scale.Small.{0} z.G (Input.Ω z)›)
                                     (@plot_proof J (fun i => Scale.Small.{0} z.G (Input.Ω z)) fun i =>
                                       ‹Scale.Small.{0} z.G (Input.Ω z)›))
                                   (fun i x => a)
                                   (@plot_fun.{1, 1, 1, 2} J (fun i => NSA.Obj.El.{0} (Input.Ω z))
                                     (fun i x => Input.Reg z) (internalSpace.{1} Dyn.{0})
                                     (internalSpace.{2} Dyn.{1})
                                     (fun i => instLawElInternalSpaceDyn.{0} (Input.Ω z))
                                     (fun i x =>
                                       @instLawSubtype.{2, 2} (NSA.Obj.El.{1} (Input.shapes z))
                                         (internalSpace.{2} Dyn.{1})
                                         (instLawElInternalSpaceDyn.{1} (Input.shapes z)) fun a =>
                                         Input.Active z a)
                                     (fun i x => a) fun J_1 r x a_2 =>
                                     @legal_auto.{2, 2} (Input.Reg z) (internalSpace.{2} Dyn.{1})
                                       (@instLawSubtype.{2, 2} (NSA.Obj.El.{1} (Input.shapes z))
                                         (internalSpace.{2} Dyn.{1})
                                         (instLawElInternalSpaceDyn.{1} (Input.shapes z)) fun a =>
                                         Input.Active z a)
                                       (@instAllLegalSubtype.{2, 2} (NSA.Obj.El.{1} (Input.shapes z))
                                         (internalSpace.{2} Dyn.{1})
                                         (instLawElInternalSpaceDyn.{1} (Input.shapes z))
                                         (instAllLegalEl.{1} (Input.shapes z)) fun a => Input.Active z a)
                                       a J_1))
                                 (fun i => x i) a_1))
                             (@legal_auto.{1, 1}
                               (NSA.Obj.El.{0} (Input.Map z (@src z r (@wirePowΩ z a) d) (@wirePowΩ z a)))
                               (internalSpace.{1} Dyn.{0})
                               (instLawElInternalSpaceDyn.{0}
                                 (Input.Map z (@src z r (@wirePowΩ z a) d) (@wirePowΩ z a)))
                               (instAllLegalEl.{0}
                                 (Input.Map z (@src z r (@wirePowΩ z a) d) (@wirePowΩ z a)))
                               (@out z r (@wirePowΩ z a) d) J)))
                     i))
                 (@Zone.image_comp z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   (@src z r (@wirePowΩ z a) d) (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                   (@Zone.ker z.G (Input.sig z)
                     (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                       (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                         (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                     (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                     (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                     (@lock z r (@wirePowΩ z a) d))
                   (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i) (@out z r (@wirePowΩ z a) d)))))
           (?_ :
             @Eq.{2}
               (@Zone z.G (Input.sig z)
                 (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                   (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                     (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                 a)
               (@Zone.image z.G (Input.sig z)
                 (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                   (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                     (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                 (@wirePowΩ z a) a (@Paint.read z r (@wirePowΩ z a) d m)
                 (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i))
               (@Zone.image z.G (Input.sig z)
                 (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                   (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                     (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                 (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a) a
                 (@Zone.image z.G (Input.sig z)
                   (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                     (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                       (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                   (@src z r (@wirePowΩ z a) d) (@Knobs.pi (Input.knobs z) (Input.Ω z) fun x => a)
                   (@Zone.ker z.G (Input.sig z)
                     (@QBar.C z.G (Input.P z) (Input.marks z) (Scale.res z.G (Input.D z)) (Input.sig z)
                       (@QGauge.toQBar z.G (Input.P z) (Input.marks z) (Input.instLightGMarks z)
                         (Scale.res z.G (Input.D z)) (Input.sig z) (@Mill.toQGauge z m)))
                     (@src z r (@wirePowΩ z a) d) (@trap z r (@wirePowΩ z a) d)
                     (@Mill.ingot z m (@src z r (@wirePowΩ z a) d) (@batch z r (@wirePowΩ z a) d))
                     (@lock z r (@wirePowΩ z a) d))
                   (@out z r (@wirePowΩ z a) d))
                 (@eval (Input.knobs z) (Input.Ω z) (fun x => a) i)))
  rfl

private theorem evalPi (m : Mill z) (N : z.Ω → m.C.Zone a) (hN : Legal N) (i) :
    (Zone.pi N).image (eval (K := z.knobs) (fun _ => a) i) = N i := by
  apply le_antisymm (Zone.image_eval_pi_le ..)
  rw [Zone.le_iff]
  intro x hx
  refine Zone.mem_image.mpr ⟨m.C.act (single (K := z.knobs) (fun _ => a) i) x,
    (Zone.mem_pi (by exact fun I => plot_fun fun J r x a_1 => legal_auto a J) hN).mpr ?_, Pin.eval_act_single_self (hW := by exact fun I => plot_fun fun J r x a_1 => legal_auto a J)⟩
  intro j
  by_cases h : j = i
  · subst j
    exact Eq.mpr
            (_root_.id
              (congrArg (Zone.contains (N i))
                (Pin.eval_act_single_self (_root_.id fun I => plot_fun fun J r x a_1 => legal_auto a J))))
            hx
  rw [Pin.eval_act_single_of_ne (hW := by exact fun I => plot_fun fun J r x a_1 => legal_auto a J) h]
  exact Zone.zero_mem _

/-- Quote for rolling noise, via projections of product. -/
def noise (m : Mill z) (d : z.Ω → r.Paint a) (hd : Legal d) :=
  noiseBudget m (Paint.pi (_hW := by exact fun I => plot_fun fun J r x a_1 => legal_auto a J) (hd := by exact fun I => hd I) d)

set_option maxRecDepth 100000 in
theorem legal_noise (m : Mill z) : Legal (fun a d hd => noise (r := r) (a := a) m d hd) := by
  unfold noise; (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 let q6 := internalSpace Dyn
                 let q7 := fun a => Input.Active z a
                 let q12 := internalSpace Dyn
                 let q13 := Space.hom q12 (Space.prod q6 (Space.prod q6 (Space.prod q6 (Space.prod q12 q12))))
                 have q41 := @instAllLegalSubtype _ _ _ (instAllLegalEl (Input.shapes z)) q7
                 have q61 := fun {q53 : Input.Reg z} (q54 : Probe) => have q59 := (fun (q55 : Probe) (q56 : NSA.Obj.El (NSA.Arr q55.obj q54.obj)) (q57 : NSA.Obj.El q55.obj → NSA.Obj.El (Input.Ω z)) (q58 : Plot q57) =>
                   @legal_auto _ _ _ q41 q53 q55 :); (@plot_fun q54 (fun i => NSA.Obj.El (Input.Ω z)) (fun i x => Input.Reg z) q12 q6 (fun i => instLawElInternalSpaceDyn (Input.Ω z)) (fun i x => instLawSubtype q7) (fun i x => q53) q59 :)
                 have q66 := fun {q62 : Input.Reg z} (q63 : NSA.Obj.El (Input.Ω z) → Paint r q62) (q64 : Legal q63) (q65 : Probe) => q64 q65
                 let q69 := Space.hom (trivialSpace Unit) (Space.witness q12)
                 exact fun (q1 : Probe) => have q71 := (fun (q2 : Probe) (q3 : NSA.Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Input.Reg z) (q5 : Plot q4) => have q68 := (fun (q8 : Probe) (q9 : NSA.Obj.El
                   (NSA.Arr q8.obj q2.obj)) (q10 : (j : NSA.Obj.El q8.obj) → NSA.Obj.El (Input.Ω z) → Paint r (q4 (ieval q9 j))) (q11 : Plot q10) => have q52 := (fun (q14 : Probe) (q15 : NSA.Obj.El (NSA.Arr q14.obj q8.obj))
                   (q16 : ∀ (j : NSA.Obj.El q14.obj), Legal (q10 (ieval q15 j))) (q17 : Plot q16) => have q18 := (Plot.app (@legal_ieval_const q14.obj q8.obj q15 q14) (plot_id q14) :); have q19 := (Plot.app
                   (@legal_ieval_const q8.obj q2.obj q9 q14) q18 :); have q20 := (Plot.app (@legal_noiseBudget _ r qi1 m q14) (Plot.app (Plot.asLegal q5 q14) q19) :); have q21 := (Plot.app (@legal_pi z r q14)
                   (@legal_auto _ _ _ indexAllLegal (Input.Ω z) q14) :); have q23 := (plot_proof (fun (q22 : NSA.Obj.El q14.obj) => qi1) :); have q24 := (@Plot.app _ _ _ _ _ _ _ _ q21 (fun (q22 : NSA.Obj.El q14.obj) => qi1) q23 :);
                   have q32 := (fun (q25 : Probe) (q26 : NSA.Obj.El (NSA.Arr q25.obj q14.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El (Input.Ω z)) (q28 : Plot q27) => have q29 := (Plot.app (@legal_ieval_const q25.obj q14.obj q26 q25)
                   (plot_id q25) :); have q30 := (Plot.app (@legal_ieval_const q14.obj q8.obj q15 q25) q29 :); have q31 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q25) q30 :); (Plot.app (Plot.asLegal q5 q25) q31 :) :);
                   have q33 := (@plot_fun q14 (fun i => NSA.Obj.El (Input.Ω z)) (fun i x => Input.Reg z) q12 q6 (fun i => instLawElInternalSpaceDyn (Input.Ω z)) (fun i x => instLawSubtype q7) (fun i x => q4 (ieval q9 (ieval q15 i))) q32 :);
                   have q34 := (Plot.app (Plot.app q24 q33) (Plot.app (Plot.asLegal q11 q14) q18) :); have q46 := (fun (q35 : NSA.Obj.El q14.obj) => fun (q36 : Probe) => have q43 := (fun (q37 : Probe) (q38 : NSA.Obj.El
                   (NSA.Arr q37.obj q36.obj)) (q39 : NSA.Obj.El q37.obj → NSA.Obj.El (Input.Ω z)) (q40 : Plot q39) => @legal_auto _ _ _ q41 (q4 (ieval q9 (ieval q15 q35))) q37 :); (@plot_fun q36 (fun i => NSA.Obj.El (Input.Ω z)) (fun i x =>
                   Input.Reg z) q12 q6 (fun i => instLawElInternalSpaceDyn (Input.Ω z)) (fun i x => instLawSubtype q7) (fun i x => q4 (ieval q9 (ieval q15 q35))) q43 :) :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ q34 q46
                   (@plot_proof q14 _ q46) :); have q50 := (fun (q48 : NSA.Obj.El q14.obj) => fun (q49 : Probe) => q16 q48 q49 :); have q51 := (@Plot.app _ _ _ _ _ _ _ _ q47 q50 (@plot_proof q14 _ q50) :); (Plot.app q20 q51 :) :);
                   (@plot_fun q8 (fun i => Legal (q10 i)) (fun i x => Scale.R z.G) (trivialSpace Unit) (Space.witness q12) (fun i => instLawTrivialSpaceUnit (Legal (q10 i))) (fun i x => Scale.instLawRWitnessInternalSpaceDyn z.G)
                   (fun i hd => noiseBudget m (Paint.pi (q10 i) q61 (q66 (q10 i) hd))) q52 :) :); (@plot_fun q2 (fun i => NSA.Obj.El (Input.Ω z) → Paint r (q4 i)) (fun i x => Legal x → Scale.R z.G) q13 q69 (fun i => instLawForallHom)
                   (fun i x => instLawForallHom) (fun i d hd => noiseBudget m (Paint.pi d q61 (q66 d hd))) q68 :) :);
                   (@plot_fun q1 (fun i => Input.Reg z) (fun i x => (d : NSA.Obj.El (Input.Ω z) → Paint r x) → Legal d → Scale.R z.G) q6 (Space.hom q13 q69) (fun i => instLawSubtype q7) (fun i x => instLawForallHom) (fun i a d hd =>
                      noiseBudget m (Paint.pi d q61 (q66 d hd))) q71 :))

theorem noise_aware (m : Mill z) (d : z.Ω → r.Paint a) (hd : Legal d) :
    Aware m (fun i => (d i).read m) (noise m d hd) := by
  unfold noise
  convert noiseBudget_aware m (Paint.pi (_hW := by exact fun I => plot_fun fun J r x a_1 => legal_auto a J) (hd := by exact fun I => hd I) d) using 1
  funext i
  rw [read_pi,evalPi m _ (by exact fun I => plot_fun fun J r_1 x a_1 => Plot.app (Plot.app (legal_read m J) (legal_auto a J)) (Plot.app (hd J) a_1))]
