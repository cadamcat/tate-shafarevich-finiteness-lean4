-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Engine.Glue
public import OAI.NumberTheory.EllipticRank.Engine.Tuple
public import OAI.NumberTheory.EllipticRank.Engine.Band

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Engine
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

open HX Motor Market
variable {s : AlphabetH} {G : Scale} {b : Budget G s} {K : Sig G}
  {H : Motor b K} {o : Obs G} {A B C : K.Wire}

namespace Motor

open Knobs

variable (H)
section
variable {J : NSA.Obj.{0}} [G.Small J] {W : J → K.Wire}
variable (E : ∀ j, H.Ticket (W j)) (hw : Legal W) (he : Legal E)

/-- Small product of tickets via channels. -/
def stack (hw : Legal W) (he : Legal E) : H.Ticket (pi W) :=
  ⟨gather (opack fun j => plug (channel s j) ▷ (E j).g),
    H.pack (fun j => plug (channel s j) ⋆ₑ (E j).x),
    b.ok_gather _ (fun j => by rw [opack_apply (by exact fun I => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ => Alphabet.Guard ρ.1.1.2)
                                                     (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2)) (Transfer.Prog.plot_push
                                 ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_1) (Transfer.Prog.plot_read
                                 ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ => Alphabet.Op ρ.1.1.2) (fun ρ => Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                 ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                 Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2) (fun ρ => Alphabet.Socket ρ.1.1.2) (fun ρ =>
                                 Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type)
                                 (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) J_1) a))) (legal_auto 0 J_1)))) (Plot.app (Plot.app (Card.legal_g J_1) (Plot.app
                                 (H.legal_port J_1) (Plot.app (hw J_1) a))) (Plot.app (he J_1) a))))]; exact (E j).ok.inPlug _),
    H.pack_good hw (by exact fun I => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2)
                         (fun ρ => (ρ.1.2 ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) (Transfer.Prog.plot_push
      ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
      (fixed Alphabet) Transfer.Prog.empty s) J_1) (Plot.app (H.legal_port J_1) (Plot.app (hw J_1) a))) (Transfer.Prog.plot_read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ => Alphabet.Op ρ.1.1.2) (fun ρ =>
      Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2) (fun ρ => Alphabet.Socket ρ.1.1.2) (fun ρ =>
      Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) J_1) a))) (legal_auto 0 J_1)))) (Plot.app (Plot.app (Card.legal_x J_1) (Plot.app (H.legal_port J_1) (Plot.app (hw J_1) a))) (Plot.app
      (he J_1) a)))) (fun j => (E j).good.inPlug _)⟩

set_option maxRecDepth 100000 in
theorem legal_stack : Legal (@stack _ _ _ _ H) := by unfold stack; (set_option backward.isDefEq.respectTransparency false in
                                                                             let q6 := internalSpace Dyn
                                                                             let q11 := trivialSpace Unit
                                                                             let q15 := K.toKnobs
                                                                             let q17 := internalSpace Dyn
                                                                             let q22 := H.toLayout
                                                                             let q47 := HFinset (claims s)
                                                                             let q69 := fun (ρ : PUnit.{1}) => Alphabet
                                                                             let q70 := Transfer.Prog.push PUnit.{1} q69 (fixed Alphabet) Transfer.Prog.empty s
                                                                             let q85 := fun (ρ : Sigma q69) => Alphabet.Socket ρ.2
                                                                             let q94 := fun (ρ : (ρ : Sigma q69) × Alphabet.Op ρ.2) => Finset (Alphabet.Claim ρ.1.2)
                                                                             let q122 := fun (ρ : Sigma q69) => ρ.2.Target
                                                                             let q135 := fun (ρ : Sigma q122) => Alphabet.Op ρ.1.2
                                                                             let q139 := fun (ρ : Sigma q135) => Alphabet.Expr ρ.1.1.2 ρ.1.2
                                                                             have q161 := instAllLegalEl (fixed (Option ((_ : Sigma q69) × Type)))
                                                                             have q327 := fun {q290 : Obj} [q291 : Scale.Small G q290] {q292 : Obj.El q290 → q15.Wire} (q293 : (j : Obj.El q290) → Ticket H (q292 j)) (q294 : Legal q292)
                                                                               (q295 : Legal q293) => have q321 := (fun (q297 : Probe) => have q319 := (fun (q298 : Probe) (q299 : Obj.El (NSA.Arr q298.obj q297.obj))
                                                                               (q300 : Obj.El q298.obj → Obj.El q290) (q301 : Plot q300) => have q304 := (fun (q302 : Obj.El q298.obj) => @Op.load._proof_1 s (plug (channel s (q300 q302)))
                                                                               ((q293 (q300 q302)).g) :); have q305 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q69)))) q70 q298 :); have q307 := (fun
                                                                               (q306 : Obj.El q298.obj) => @post._proof_1 s (channel s (q300 q306)) 0 :); have q309 := (fun (q308 : Obj.El q298.obj) => @channel._proof_1 q290 s (q300 q308) :);
                                                                               have q310 := (@legal_auto _ _ _ q161 (Transfer.Prog.push (Sigma q69) (fun ρ => Type) (GermKit.U.standard Type) q70 q290) q298 :);
                                                                               have q311 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2) q310 q301 :); have q312 := (@Transfer.Prog.plot_push _ _ q85 _ _ (fun i => channel s (q300 i)) q305
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q309 q311) :); have q313 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q298 :);
                                                                               have q314 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q307 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q312 q313) :); have q315 := (@Transfer.Prog.plot_push _ _
                                                                               (fun ρ => Alphabet.Op ρ.2) _ _ (fun i => plug (channel s (q300 i))) q305 q314 :); have q316 := (Plot.app (@Layout.legal_port s G b K q22 q298) (Plot.app
                                                                               (q294 q298) q301) :); have q317 := (Plot.app (Plot.app (@Card.legal_g s G b q298) q316) (Plot.app (q295 q298) q301) :);
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q304 (Transfer.Prog.plot_push _ q94 q315 q317) :) :); (@plot_fun q297 (fun i => Obj.El q290) (fun i x => Guard s) q17 q6
                                                                               (fun i => instLawElInternalSpaceDyn q290) (fun i x => instLawElInternalSpaceDyn q47) (fun i j => Op.load (plug (channel s j)) (q293 j).g) q319 :) :);
                                                                               have q326 := (fun (q296 : Obj.El q290) => have q322 := (@opack_apply _ _ (@Scale.Small.testable _ _ q291) _ q321 q296 :); have q323 := (@congrArg _ Prop _ _
                                                                               (fun _a => Budget.Ok b _a) q322 :); have q324 := (@Card.ok s G b (q22.port (q292 q296)) (q293 q296) :); (Eq.mpr (_root_.id q323) (Budget.Ok.inPlug q324
                                                                               (channel s q296)) :) :); (@Budget.ok_gather _ _ _ _ q291 _ q326 :)
                                                                             have q362 := fun {q328 : Obj} [q329 : Scale.Small G q328] {q330 : Obj.El q328 → q15.Wire} (q331 : (j : Obj.El q328) → Ticket H (q330 j)) (q332 : Legal q330)
                                                                               (q333 : Legal q331) => have q358 := (fun (q334 : Probe) => have q356 := (fun (q335 : Probe) (q336 : Obj.El (NSA.Arr q335.obj q334.obj))
                                                                               (q337 : Obj.El q335.obj → Obj.El q328) (q338 : Plot q337) => have q341 := (fun (q339 : Obj.El q335.obj) => @Op.act._proof_1 s (q22.port (q330 (q337 q339))) (plug
                                                                               (channel s (q337 q339))) ((q331 (q337 q339)).x) :); have q342 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q69)))) q70 q335 :);
                                                                               have q343 := (Plot.app (@Layout.legal_port s G b K q22 q335) (Plot.app (q332 q335) q338) :); have q345 := (fun (q344 : Obj.El q335.obj) => @post._proof_1 s
                                                                               (channel s (q337 q344)) 0 :); have q347 := (fun (q346 : Obj.El q335.obj) => @channel._proof_1 q328 s (q337 q346) :); have q348 := (@legal_auto _ _ _ q161
                                                                               (Transfer.Prog.push (Sigma q69) (fun ρ => Type) (GermKit.U.standard Type) q70 q328) q335 :); have q349 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2) q348 q338 :);
                                                                               have q350 := (@Transfer.Prog.plot_push _ _ q85 _ _ (fun i => channel s (q337 i)) q342 (@Transfer.Prog.plot_read _ _ _ _ _ _ q347 q349) :);
                                                                               have q351 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q335 :); have q352 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q345 (Transfer.Prog.plot_push _
                                                                               (fun ρ => ℝ) q350 q351) :); have q353 := (@Transfer.Prog.plot_push _ _ q135 _ _ (fun i => plug (channel s (q337 i)))
                                                                               (Transfer.Prog.plot_push _ q122 q342 q343) q352 :); have q354 := (Plot.app (Plot.app (@Card.legal_x s G b q335) q343) (Plot.app (q333 q335) q338) :);
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q341 (Transfer.Prog.plot_push _ q139 q353 q354) :) :); (@plot_fun q334 (fun i => Obj.El q328) (fun i x => Expr (q22.port
                                                                               (q330 x))) q17 q6 (fun i => instLawElInternalSpaceDyn q328) (fun i x => instLawElInternalSpaceDyn (exprs (q22.port (q330 x)))) (fun i j => Op.act (plug
                                                                               (channel s j)) (q331 j).x) q356 :) :); have q361 := (fun (q359 : Obj.El q328) => have q360 := (@Card.good s G b (q22.port (q330 q359)) (q331 q359) :);
                                                                               (Budget.Good.inPlug q360 (channel s q359) :) :); (@pack_good _ _ _ _ _ _ q329 _ q332 _ q358 q361 :)
                                                                             let q367 := Space.hom q11 (Space.hom q11 Card.space)
                                                                             let q370 := Space.hom (Space.hom q17 Card.space) q367
                                                                             let q373 := Space.hom (Space.hom q17 q6) q370
                                                                             exact fun (q1 : Probe) => have q375 := (fun (q2 : Probe) (q3 : Obj.El (NSA.Arr q2.obj q1.obj)) (q4 : Obj.El.{3} (Probe.obj q2) → Obj.{0}) (q5 : Plot q4) =>
                                                                               have q372 := (fun (q7 : Probe) (q8 : Obj.El (NSA.Arr q7.obj q2.obj)) (q9 : ∀ (j : Obj.El q7.obj), Scale.Small G (q4 (ieval q8 j))) (q10 : Plot q9) =>
                                                                               have q369 := (fun (q12 : Probe) (q13 : Obj.El (NSA.Arr q12.obj q7.obj)) (q14 : (j : Obj.El q12.obj) → Obj.El (q4 (ieval q8 (ieval q13 j))) → q15.Wire)
                                                                               (q16 : Plot q14) => have q366 := (fun (q18 : Probe) (q19 : Obj.El (NSA.Arr q18.obj q12.obj)) (q20 : (j : Obj.El q18.obj) → (j_1 : Obj.El (q4 (ieval q8 (ieval q13
                                                                               (ieval q19 j))))) → Ticket H (q14 (ieval q19 j) j_1)) (q21 : Plot q20) => have q364 := (fun (q23 : Probe) (q24 : Obj.El (NSA.Arr q23.obj q18.obj))
                                                                               (q25 : ∀ (j : Obj.El q23.obj), Legal (q14 (ieval q19 (ieval q24 j)))) (q26 : Plot q25) => have q252 := (fun (q215 : Probe) (q216 : Obj.El
                                                                               (NSA.Arr q215.obj q23.obj)) (q217 : ∀ (j : Obj.El q215.obj), Legal (q20 (ieval q24 (ieval q216 j)))) (q218 : Obj.El q215.obj) => have q219 := (q9 (ieval q13
                                                                               (ieval q19 (ieval q24 (ieval q216 q218)))) :); have q246 := (fun (q221 : Probe) => have q244 := (fun (q222 : Probe) (q223 : Obj.El (NSA.Arr q222.obj q221.obj))
                                                                               (q224 : Obj.El q222.obj → Obj.El (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q216 q218))))))) (q225 : Plot q224) => have q228 := (fun
                                                                               (q226 : Obj.El q222.obj) => @Op.load._proof_1 s (plug (channel s (q224 q226))) ((q20 (ieval q24 (ieval q216 q218)) (q224 q226)).g) :);
                                                                               have q229 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q69)))) q70 q222 :); have q231 := (fun (q230 : Obj.El q222.obj) => @post._proof_1 s
                                                                               (channel s (q224 q230)) 0 :); have q234 := (fun (q232 : Obj.El q222.obj) => @channel._proof_1 (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24
                                                                               (ieval q216 q218)))))) s (q224 q232) :); have q235 := (@legal_auto _ _ _ q161 (Transfer.Prog.push (Sigma q69) (fun ρ => Type) (GermKit.U.standard Type) q70 (q4
                                                                               (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q216 q218))))))) q222 :); have q236 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2) q235 q225 :);
                                                                               have q237 := (@Transfer.Prog.plot_push _ _ q85 _ _ (fun i => channel s (q224 i)) q229 (@Transfer.Prog.plot_read _ _ _ _ _ _ q234 q236) :);
                                                                               have q238 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q222 :); have q239 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q231 (Transfer.Prog.plot_push _
                                                                               (fun ρ => ℝ) q237 q238) :); have q240 := (@Transfer.Prog.plot_push _ _ (fun ρ => Alphabet.Op ρ.2) _ _ (fun i => plug (channel s (q224 i))) q229 q239 :);
                                                                               have q241 := (Plot.app (@Layout.legal_port s G b K q22 q222) (Plot.app (q25 (ieval q216 q218) q222) q225) :); have q242 := (Plot.app (Plot.app
                                                                               (@Card.legal_g s G b q222) q241) (Plot.app (q217 q218 q222) q225) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q228 (Transfer.Prog.plot_push _ q94 q240 q242) :) :);
                                                                               (@plot_fun q221 (fun i => Obj.El (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q216 q218))))))) (fun i x => Guard s) q17 q6 (fun i =>
                                                                               instLawElInternalSpaceDyn (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q216 q218))))))) (fun i x => instLawElInternalSpaceDyn q47) (fun i j => Op.load
                                                                               (plug (channel s j)) (q20 (ieval q24 (ieval q216 q218)) j).g) q244 :) :); have q251 := (fun (q220 : Obj.El (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24
                                                                               (ieval q216 q218))))))) => have q247 := (@opack_apply _ _ (@Scale.Small.testable G _ q219) _ q246 q220 :); have q248 := (@congrArg _ Prop _ _ (fun _a =>
                                                                               Budget.Ok b _a) q247 :); have q249 := (@Card.ok s G b (q22.port (q14 (ieval q19 (ieval q24 (ieval q216 q218))) q220)) (q20 (ieval q24
                                                                               (ieval q216 q218)) q220) :); (Eq.mpr (_root_.id q248) (Budget.Ok.inPlug q249 (channel s q220)) :) :); (@Budget.ok_gather _ _ _ _ q219 _ q251 :) :);
                                                                               have q288 := (fun (q253 : Probe) (q254 : Obj.El (NSA.Arr q253.obj q23.obj)) (q255 : ∀ (j : Obj.El q253.obj), Legal (q20 (ieval q24 (ieval q254 j))))
                                                                               (q256 : Obj.El q253.obj) => have q257 := (q9 (ieval q13 (ieval q19 (ieval q24 (ieval q254 q256)))) :); have q283 := (fun (q258 : Probe) => have q281 := (fun
                                                                               (q259 : Probe) (q260 : Obj.El (NSA.Arr q259.obj q258.obj)) (q261 : Obj.El q259.obj → Obj.El (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24
                                                                               (ieval q254 q256))))))) (q262 : Plot q261) => have q265 := (fun (q263 : Obj.El q259.obj) => @Op.act._proof_1 s (q22.port (q14 (ieval q19 (ieval q24
                                                                               (ieval q254 q256))) (q261 q263))) (plug (channel s (q261 q263))) ((q20 (ieval q24 (ieval q254 q256)) (q261 q263)).x) :); have q266 := (@legal_auto _ _ _
                                                                               (instAllLegalEl (fixed (Option (Sigma q69)))) q70 q259 :); have q267 := (Plot.app (@Layout.legal_port s G b K q22 q259) (Plot.app (q25
                                                                               (ieval q254 q256) q259) q262) :); have q269 := (fun (q268 : Obj.El q259.obj) => @post._proof_1 s (channel s (q261 q268)) 0 :); have q272 := (fun
                                                                               (q270 : Obj.El q259.obj) => @channel._proof_1 (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q254 q256)))))) s (q261 q270) :);
                                                                               have q273 := (@legal_auto _ _ _ q161 (Transfer.Prog.push (Sigma q69) (fun ρ => Type) (GermKit.U.standard Type) q70 (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24
                                                                               (ieval q254 q256))))))) q259 :); have q274 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2) q273 q262 :); have q275 := (@Transfer.Prog.plot_push _ _ q85 _ _
                                                                               (fun i => channel s (q261 i)) q266 (@Transfer.Prog.plot_read _ _ _ _ _ _ q272 q274) :); have q276 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q259 :);
                                                                               have q277 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q269 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q275 q276) :);
                                                                               have q278 := (@Transfer.Prog.plot_push _ _ q135 _ _ (fun i => plug (channel s (q261 i))) (Transfer.Prog.plot_push _ q122 q266 q267) q277 :);
                                                                               have q279 := (Plot.app (Plot.app (@Card.legal_x s G b q259) q267) (Plot.app (q255 q256 q259) q262) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q265
                                                                               (Transfer.Prog.plot_push _ q139 q278 q279) :) :); (@plot_fun q258 (fun i => Obj.El (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q254 q256)))))))
                                                                               (fun i x => Expr (q22.port (q14 (ieval q19 (ieval q24 (ieval q254 q256))) x))) q17 q6 (fun i => instLawElInternalSpaceDyn (q4 (ieval q8 (ieval q13 (ieval q19
                                                                               (ieval q24 (ieval q254 q256))))))) (fun i x => instLawElInternalSpaceDyn (exprs (q22.port (q14 (ieval q19 (ieval q24 (ieval q254 q256))) x)))) (fun i j => Op.act
                                                                               (plug (channel s j)) (q20 (ieval q24 (ieval q254 q256)) j).x) q281 :) :); have q286 := (fun (q284 : Obj.El (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24
                                                                               (ieval q254 q256))))))) => have q285 := (@Card.good s G b (q22.port (q14 (ieval q19 (ieval q24 (ieval q254 q256))) q284)) (q20 (ieval q24
                                                                               (ieval q254 q256)) q284) :); (Budget.Good.inPlug q285 (channel s q284) :) :); (@pack_good _ _ _ _ _ _ q257 _ (q25 (ieval q254 q256)) _ q283 q286 :) :);
                                                                               have q289 : (∀ (q27 : Probe) (q28 : Obj.El (NSA.Arr q27.obj q23.obj)) (q29 : ∀ (j : Obj.El q27.obj), Legal (α := (j_1 : Obj.El (q4 (ieval q8 (ieval q13
                                                                                 (ieval q19 (ieval q24 (ieval q28 j))))))) → Ticket H (q14 (ieval q19 (ieval q24 (ieval q28 j))) j_1)) (q20 (ieval q24 (ieval q28 j)))), Plot (α := fun
                                                                                 (i : Obj.El q27.obj) => Legal (α := (j_1 : Obj.El (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q28 i))))))) → Ticket H (q14 (ieval q19 (ieval q24
                                                                                 (ieval q28 i))) j_1)) (q20 (ieval q24 (ieval q28 i)))) (S := q11) q29 → Plot (α := fun (i : Obj.El q27.obj) => Card b (q22.port (pi (I := q4 (ieval q8
                                                                                 (ieval q13 (ieval q19 (ieval q24 (ieval q28 i)))))) (q14 (ieval q19 (ieval q24 (ieval q28 i))))))) (S := Card.space) fun (i : Obj.El q27.obj) =>
                                                                                 { g := gather (I := q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q28 i)))))) (opack fun (j : Obj.El (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24
                                                                                     (ieval q28 i))))))) => Op.load (plug (channel s j)) (q20 (ieval q24 (ieval q28 i)) j).g), x := pack H fun (j : Obj.El (q4 (ieval q8 (ieval q13 (ieval q19
                                                                                     (ieval q24 (ieval q28 i))))))) => Op.act (plug (channel s j)) (q20 (ieval q24 (ieval q28 i)) j).x, ok := (fun (i : Obj.El q27.obj) =>
                                                                                     q252 q27 q28 q29 i) i, good := (fun (i : Obj.El q27.obj) => q288 q27 q28 q29 i) i }) := (fun (q27 : Probe) (q28 : Obj.El (NSA.Arr q27.obj q23.obj))
                                                                               (q29 : ∀ (j : Obj.El q27.obj), Legal (q20 (ieval q24 (ieval q28 j)))) (q30 : Plot q29) => have q31 := (Plot.app (@legal_ieval_const q27.obj q23.obj q28 q27)
                                                                               (plot_id q27) :); have q32 := (Plot.app (@legal_ieval_const q23.obj q18.obj q24 q27) q31 :); have q33 := (Plot.app
                                                                               (@legal_ieval_const q18.obj q12.obj q19 q27) q32 :); have q34 := (Plot.app (@legal_ieval_const q12.obj q7.obj q13 q27) q33 :); have q35 := (Plot.app
                                                                               (@legal_ieval_const q7.obj q2.obj q8 q27) q34 :); have q36 := (Plot.app (@Coherent.legal_pi _ (@Sig.coherent G K) q27) (Plot.app (Plot.asLegal q5 q27) q35) :);
                                                                               have q39 := (fun (q37 : Obj.El q27.obj) => have q38 := (q9 (ieval q13 (ieval q19 (ieval q24 (ieval q28 q37)))) :); (@Sig.arity _ K _ q38 :) :);
                                                                               have q40 := (@Plot.app _ _ _ _ _ _ _ _ q36 q39 (@plot_proof q27 _ q39) :); have q41 := (Plot.app q40 (Plot.app (Plot.asLegal q16 q27) q33) :);
                                                                               have q42 := (Plot.app (@Layout.legal_port s G b K q22 q27) q41 :);
                                                                               have q49 : (∀ (q43 : Obj.El q27.obj), @Transfer.Prog.Fits ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type 1) × Finset ρ.1.2) × (ρ.1.1.2 → Finset ρ.1.2)) (fun ρ =>
                                                                                 Finset ρ.1.1.2) (fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type 1) × Finset ρ.1.2) × (ρ.1.1.2 → Finset ρ.1.2)) => @Finset.biUnion ρ.1.1.1.2 ρ.1.1.2
                                                                                 (fun a b => Classical.propDecidable (a = b)) ρ.1.2 ρ.2) (@Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type 1) × Finset ρ.1.2) (fun ρ =>
                                                                                 ρ.1.1.2 → Finset ρ.1.2) (NSA.Arr (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q28 q43)))))) q47) (@Transfer.Prog.push
                                                                                 ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => Finset ρ.1.2) (HFinset (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q28 q43)))))))
                                                                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) (GermKit.U.standard (Type 1)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                 (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q28 q43))))))) (claims s)) (@Transfer.Prog.read
                                                                                 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.snd) (fun (ρ : (_ : PUnit.{1}) × Type) => @dite (Finset ρ.snd) (Finite ρ.snd) (Classical.propDecidable
                                                                                 (Finite ρ.snd)) (fun (x51 : Finite ρ.snd) => @Finset.univ ρ.snd (Fintype.ofFinite ρ.snd)) (fun x => ∅)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                                 (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q28 q43))))))) (Transfer.Prog.readType
                                                                                 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.snd) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (q4 (ieval q8
                                                                                 (ieval q13 (ieval q19 (ieval q24 (ieval q28 q43)))))))) gather._proof_1)) (opack fun j => Op.load (plug (channel s j)) (q20 (ieval q24
                                                                                 (ieval q28 q43)) j).g)) q47) := (fun (q43 : Obj.El q27.obj) => let q44 := (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q28 q43))))) :);
                                                                               let q45 := (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q44 :); have q46 := (@gather._proof_1 q44 :);
                                                                               (@splice._proof_1 q44 (claims s) (@Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (fun (ρ : (_ : PUnit.{1}) × Type) => @dite (Finset ρ.2)
                                                                               (Finite ρ.2) (Classical.propDecidable (Finite ρ.2)) (fun (x51 : Finite ρ.2) => @Finset.univ ρ.2 (Fintype.ofFinite ρ.2)) (fun x => ∅)) q45 (Transfer.Prog.readType
                                                                               ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q45) q46) (opack fun j => Op.load (plug (channel s j)) (q20 (ieval q24 (ieval q28 q43)) j).g) :) :);
                                                                               have q50 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q27 :); have q51 := (Transfer.Prog.plot_push _ (fun ρ => Type) q50
                                                                               (Plot.app (Plot.asLegal q5 q27) q35) :); have q52 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard (Type 1))) (claims s) q27 :);
                                                                               have q53 := (Transfer.Prog.plot_push _ (fun ρ => Type 1) q51 q52 :); have q56 := (fun (q54 : Obj.El q27.obj) => @gather._proof_1 (q4 (ieval q8 (ieval q13
                                                                               (ieval q19 (ieval q24 (ieval q28 q54)))))) :); have q57 := (@Transfer.Prog.plot_push _ _ (fun ρ => Finset ρ.1.2) (fun i => HFinset (q4 (ieval q8 (ieval q13
                                                                               (ieval q19 (ieval q24 (ieval q28 i))))))) _ _ q53 (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q51) :); have q60 := (fun (q58 : Obj.El q27.obj) => have q59 := (q9
                                                                               (ieval q13 (ieval q19 (ieval q24 (ieval q28 q58)))) :); (@Scale.Small.testable _ _ q59 :) :); have q61 := (@legal_auto _ _ _ (instAllLegalEl (GermKit.U.standard
                                                                               (Type 1))) q47 q27 :); have q96 := (fun (q62 : Probe) (q63 : Obj.El (NSA.Arr q62.obj q27.obj)) (q64 : (j : Obj.El q62.obj) → Obj.El (q4 (ieval q8 (ieval q13
                                                                               (ieval q19 (ieval q24 (ieval q28 (ieval q63 j)))))))) (q65 : Plot q64) => have q68 := (fun (q66 : Obj.El q62.obj) => @Op.load._proof_1 s (plug (channel s
                                                                               (q64 q66))) ((q20 (ieval q24 (ieval q28 (ieval q63 q66))) (q64 q66)).g) :); have q71 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option
                                                                               (Sigma q69)))) q70 q62 :); have q73 := (fun (q72 : Obj.El q62.obj) => @post._proof_1 s (channel s (q64 q72)) 0 :); have q76 := (fun (q74 : Obj.El q62.obj) =>
                                                                               @channel._proof_1 (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q28 (ieval q63 q74))))))) s (q64 q74) :); have q77 := (Plot.app
                                                                               (@legal_ieval_const q62.obj q27.obj q63 q62) (plot_id q62) :); have q78 := (Plot.app (@legal_ieval_const q27.obj q23.obj q28 q62) q77 :); have q79 := (Plot.app
                                                                               (@legal_ieval_const q23.obj q18.obj q24 q62) q78 :); have q80 := (Plot.app (@legal_ieval_const q18.obj q12.obj q19 q62) q79 :); have q81 := (Plot.app
                                                                               (@legal_ieval_const q12.obj q7.obj q13 q62) q80 :); have q82 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q62) q81 :);
                                                                               have q83 := (Transfer.Prog.plot_push _ (fun ρ => Type) q71 (Plot.app (Plot.asLegal q5 q62) q82) :); have q84 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q76
                                                                               (Transfer.Prog.plot_push _ (fun ρ => ρ.2) q83 q65) :); have q86 := (@Transfer.Prog.plot_push _ _ q85 _ _ (fun i => channel s (q64 i)) q71 q84 :);
                                                                               have q87 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q62 :); have q88 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 (Transfer.Prog.plot_push _ (fun ρ =>
                                                                               ℝ) q86 q87) :); have q89 := (@Transfer.Prog.plot_push _ _ (fun ρ => Alphabet.Op ρ.2) _ _ (fun i => plug (channel s (q64 i))) q71 q88 :); have q90 := (Plot.app
                                                                               (Plot.app (Plot.asLegal q16 q62) q80) q65 :); have q91 := (Plot.app (@Layout.legal_port s G b K q22 q62) q90 :); have q92 := (Plot.app (Plot.app
                                                                               (Plot.asLegal q21 q62) q79) q65 :); have q93 := (Plot.app (Plot.app (@Card.legal_g s G b q62) q91) q92 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q68
                                                                               (Transfer.Prog.plot_push _ q94 q89 q93) :) :); let q97 := (fun i => Obj.El (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q28 i)))))) :);
                                                                               have q98 := (@plot_fun q27 q97 (fun i x => Guard s) q17 q6 (fun i => instLawElInternalSpaceDyn (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q28 i)))))))
                                                                               (fun i x => instLawElInternalSpaceDyn q47) (fun i j => Op.load (plug (channel s j)) (q20 (ieval q24 (ieval q28 i)) j).g) q96 :);
                                                                               have q99 := (@plot_opack _ _ _ q60 _ (Plot.app (Plot.asLegal q5 q27) q35) q61 q98 :); have q100 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                               ρ.1.1.2 → Finset ρ.1.2) q57 q99 :); have q101 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Card.legal_mk s G b q27) q42) (fun i => gather (opack fun j => Op.load
                                                                               (plug (channel s j)) (q20 (ieval q24 (ieval q28 i)) j).g)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q100) :); have q102 := (Plot.app (@legal_pack s G b K H q27)
                                                                               (Plot.app (Plot.asLegal q5 q27) q35) :); have q105 := (fun (q103 : Obj.El q27.obj) => q9 (ieval q13 (ieval q19 (ieval q24 (ieval q28 q103)))) :);
                                                                               have q106 := (@Plot.app _ _ _ _ _ _ _ _ q102 q105 (@plot_proof q27 _ q105) :); have q107 := (Plot.app q106 (Plot.app (Plot.asLegal q16 q27) q33) :);
                                                                               have q141 := (fun (q108 : Probe) (q109 : Obj.El (NSA.Arr q108.obj q27.obj)) (q110 : (j : Obj.El q108.obj) → Obj.El (q4 (ieval q8 (ieval q13 (ieval q19 (ieval q24
                                                                               (ieval q28 (ieval q109 j)))))))) (q111 : Plot q110) => have q114 := (fun (q112 : Obj.El q108.obj) => @Op.act._proof_1 s (q22.port (q14 (ieval q19 (ieval q24
                                                                               (ieval q28 (ieval q109 q112)))) (q110 q112))) (plug (channel s (q110 q112))) ((q20 (ieval q24 (ieval q28 (ieval q109 q112))) (q110 q112)).x) :);
                                                                               have q115 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q69)))) q70 q108 :); have q116 := (Plot.app (@legal_ieval_const q108.obj q27.obj q109 q108)
                                                                               (plot_id q108) :); have q117 := (Plot.app (@legal_ieval_const q27.obj q23.obj q28 q108) q116 :); have q118 := (Plot.app
                                                                               (@legal_ieval_const q23.obj q18.obj q24 q108) q117 :); have q119 := (Plot.app (@legal_ieval_const q18.obj q12.obj q19 q108) q118 :); have q120 := (Plot.app
                                                                               (Plot.app (Plot.asLegal q16 q108) q119) q111 :); have q121 := (Plot.app (@Layout.legal_port s G b K q22 q108) q120 :); have q124 := (fun
                                                                               (q123 : Obj.El q108.obj) => @post._proof_1 s (channel s (q110 q123)) 0 :); have q127 := (fun (q125 : Obj.El q108.obj) => @channel._proof_1 (q4 (ieval q8
                                                                               (ieval q13 (ieval q19 (ieval q24 (ieval q28 (ieval q109 q125))))))) s (q110 q125) :); have q128 := (Plot.app
                                                                               (@legal_ieval_const q12.obj q7.obj q13 q108) q119 :); have q129 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q108) q128 :);
                                                                               have q130 := (Transfer.Prog.plot_push _ (fun ρ => Type) q115 (Plot.app (Plot.asLegal q5 q108) q129) :); have q131 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                               ρ.2) q130 q111 :); have q132 := (@Transfer.Prog.plot_push _ _ q85 _ _ (fun i => channel s (q110 i)) q115 (@Transfer.Prog.plot_read _ _ _ _ _ _ q127 q131) :);
                                                                               have q133 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q108 :); have q134 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q124 (Transfer.Prog.plot_push _
                                                                               (fun ρ => ℝ) q132 q133) :); have q136 := (@Transfer.Prog.plot_push _ _ q135 _ _ (fun i => plug (channel s (q110 i)))
                                                                               (Transfer.Prog.plot_push _ q122 q115 q121) q134 :); have q137 := (Plot.app (Plot.app (Plot.asLegal q21 q108) q118) q111 :); have q138 := (Plot.app (Plot.app
                                                                               (@Card.legal_x s G b q108) q121) q137 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q114 (Transfer.Prog.plot_push _ q139 q136 q138) :) :);
                                                                               have q142 := (@plot_fun q27 q97 (fun i x => Expr (q22.port (q14 (ieval q19 (ieval q24 (ieval q28 i))) x))) q17 q6 (fun i => instLawElInternalSpaceDyn (q4
                                                                               (ieval q8 (ieval q13 (ieval q19 (ieval q24 (ieval q28 i))))))) (fun i x => instLawElInternalSpaceDyn (exprs (q22.port (q14 (ieval q19 (ieval q24
                                                                               (ieval q28 i))) x)))) (fun i j => Op.act (plug (channel s j)) (q20 (ieval q24 (ieval q28 i)) j).x) q141 :);
                                                                               have q179 : (∀ (q143 : Obj.El q27.obj), Budget.Ok b (gather (opack fun j => Op.load (plug (channel s j)) (q20 (ieval q24 (ieval q28 q143)) j).g))) := (fun
                                                                               (q143 : Obj.El q27.obj) => let q144 := (ieval q24 (ieval q28 q143) :); let q146 := (q4 (ieval q8 (ieval q13 (ieval q19 q144))) :);
                                                                               have q147 := (@Scale.Small.testable _ _ (q9 (ieval q13 (ieval q19 q144))) :); have q173 := (fun (q148 : Probe) => have q171 := (fun (q149 : Probe) (q150 : Obj.El
                                                                               (NSA.Arr q149.obj q148.obj)) (q151 : Obj.El q149.obj → Obj.El q146) (q152 : Plot q151) => have q155 := (fun (q153 : Obj.El q149.obj) => @Op.load._proof_1 s (plug
                                                                               (channel s (q151 q153))) ((q20 q144 (q151 q153)).g) :); have q156 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q69)))) q70 q149 :);
                                                                               have q158 := (fun (q157 : Obj.El q149.obj) => @post._proof_1 s (channel s (q151 q157)) 0 :); have q160 := (fun (q159 : Obj.El q149.obj) =>
                                                                               @channel._proof_1 q146 s (q151 q159) :); have q162 := (@legal_auto _ _ _ q161 (Transfer.Prog.push (Sigma q69) (fun ρ => Type)
                                                                               (GermKit.U.standard Type) q70 q146) q149 :); have q163 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2) q162 q152 :);
                                                                               have q164 := (@Transfer.Prog.plot_push _ _ q85 _ _ (fun i => channel s (q151 i)) q156 (@Transfer.Prog.plot_read _ _ _ _ _ _ q160 q163) :);
                                                                               have q165 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q149 :); have q166 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q158 (Transfer.Prog.plot_push _
                                                                               (fun ρ => ℝ) q164 q165) :); have q167 := (@Transfer.Prog.plot_push _ _ (fun ρ => Alphabet.Op ρ.2) _ _ (fun i => plug (channel s (q151 i))) q156 q166 :);
                                                                               have q168 := (Plot.app (@Layout.legal_port s G b K q22 q149) (Plot.app (q25 (ieval q28 q143) q149) q152) :); have q169 := (Plot.app (Plot.app
                                                                               (@Card.legal_g s G b q149) q168) (Plot.app (q29 q143 q149) q152) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q155 (Transfer.Prog.plot_push _ q94 q167 q169) :) :);
                                                                               (@plot_fun q148 (fun i => Obj.El q146) (fun i x => Guard s) q17 q6 (fun i => instLawElInternalSpaceDyn q146) (fun i x => instLawElInternalSpaceDyn q47)
                                                                               (fun i j => Op.load (plug (channel s j)) (q20 q144 j).g) q171 :) :); have q177 := (fun (q145 : Obj.El q146) => have q174 := (@congrArg _ Prop _ _ (fun _a =>
                                                                               Budget.Ok b _a) (@opack_apply _ _ q147 _ q173 q145) :); have q175 := (@Card.ok s G b (q22.port (q14 (ieval q19 q144) q145)) (q20 q144 q145) :); (Eq.mpr
                                                                               (_root_.id q174) (Budget.Ok.inPlug q175 (channel s q145)) :) :); (@Budget.ok_gather _ _ _ _ (q9 (ieval q13 (ieval q19 q144))) _ q177 :) :);
                                                                               have q180 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q101 (Plot.app q107 q142)) q179 (@plot_proof q27 _ q179) :);
                                                                               have q213 : (∀ (q181 : Obj.El q27.obj), Budget.Good b (pack H fun j => Op.act (plug (channel s j)) (q20 (ieval q24 (ieval q28 q181)) j).x)) := (fun
                                                                               (q181 : Obj.El q27.obj) => let q182 := (ieval q19 (ieval q24 (ieval q28 q181)) :); let q187 := (q4 (ieval q8 (ieval q13 q182)) :); have q208 := (fun
                                                                               (q183 : Probe) => have q206 := (fun (q184 : Probe) (q185 : Obj.El (NSA.Arr q184.obj q183.obj)) (q186 : Obj.El q184.obj → Obj.El q187) (q188 : Plot q186) =>
                                                                               have q191 := (fun (q189 : Obj.El q184.obj) => @Op.act._proof_1 s (q22.port (q14 q182 (q186 q189))) (plug (channel s (q186 q189))) ((q20 (ieval q24
                                                                               (ieval q28 q181)) (q186 q189)).x) :); have q192 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q69)))) q70 q184 :); have q193 := (Plot.app
                                                                               (@Layout.legal_port s G b K q22 q184) (Plot.app (q25 (ieval q28 q181) q184) q188) :); have q195 := (fun (q194 : Obj.El q184.obj) => @post._proof_1 s (channel s
                                                                               (q186 q194)) 0 :); have q197 := (fun (q196 : Obj.El q184.obj) => @channel._proof_1 q187 s (q186 q196) :); have q198 := (@legal_auto _ _ _ q161
                                                                               (Transfer.Prog.push (Sigma q69) (fun ρ => Type) (GermKit.U.standard Type) q70 q187) q184 :); have q199 := (Transfer.Prog.plot_push _ (fun ρ => ρ.2) q198 q188 :);
                                                                               have q200 := (@Transfer.Prog.plot_push _ _ q85 _ _ (fun i => channel s (q186 i)) q192 (@Transfer.Prog.plot_read _ _ _ _ _ _ q197 q199) :);
                                                                               have q201 := (@legal_auto _ _ _ (instAllLegalEl (fixed ℝ)) 0 q184 :); have q202 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q195 (Transfer.Prog.plot_push _
                                                                               (fun ρ => ℝ) q200 q201) :); have q203 := (@Transfer.Prog.plot_push _ _ q135 _ _ (fun i => plug (channel s (q186 i)))
                                                                               (Transfer.Prog.plot_push _ q122 q192 q193) q202 :); have q204 := (Plot.app (Plot.app (@Card.legal_x s G b q184) q193) (Plot.app (q29 q181 q184) q188) :);
                                                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q191 (Transfer.Prog.plot_push _ q139 q203 q204) :) :); (@plot_fun q183 (fun i => Obj.El q187) (fun i x => Expr (q22.port
                                                                               (q14 q182 x))) q17 q6 (fun i => instLawElInternalSpaceDyn q187) (fun i x => instLawElInternalSpaceDyn (exprs (q22.port (q14 q182 x)))) (fun i j => Op.act (plug
                                                                               (channel s j)) (q20 (ieval q24 (ieval q28 q181)) j).x) q206 :) :); have q211 := (fun (q209 : Obj.El q187) => have q210 := (@Card.good s G b (q22.port
                                                                               (q14 q182 q209)) (q20 (ieval q24 (ieval q28 q181)) q209) :); (Budget.Good.inPlug q210 (channel s q209) :) :); (@pack_good _ _ _ _ _ _ (q9 (ieval q13 q182)) _
                                                                               (q25 (ieval q28 q181)) _ q208 q211 :) :); (@Plot.app _ _ _ _ _ _ _ _ q180 q213 (@plot_proof q27 _ q213) :) :); (@plot_fun q23 (fun i => Legal (q20
                                                                               (ieval q24 i))) (fun i x => Card b (q22.port (pi (q14 (ieval q19 (ieval q24 i)))))) q11 Card.space (fun i => instLawTrivialSpaceUnit (Legal (q20 (ieval q24 i))))
                                                                               (fun i x => Card.instLawSpace) (fun i he => { g := gather (opack fun j => Op.load (plug (channel s j)) (q20 (ieval q24 i) j).g), x := pack H fun j => Op.act
                                                                                                                               (plug (channel s j)) (q20 (ieval q24 i) j).x, ok := q327 (q20 (ieval q24 i)) (q25 i) he, good := q362 (q20
                                                                                                                               (ieval q24 i)) (q25 i) he }) q289 :) :); (@plot_fun q18 (fun i => Legal (q14 (ieval q19 i))) (fun i x => Legal
                                                                               (q20 i) → Card b (q22.port (pi (q14 (ieval q19 i))))) q11 (Space.hom q11 Card.space) (fun i => instLawTrivialSpaceUnit (Legal (q14 (ieval q19 i)))) (fun i x =>
                                                                               instLawForallHom) (fun i hw he => { g := gather (opack fun j => Op.load (plug (channel s j)) (q20 i j).g), x := pack H fun j => Op.act (plug (channel s j))
                                                                                                                     (q20 i j).x, ok := q327 (q20 i) hw he, good := q362 (q20 i) hw he }) q364 :) :); (@plot_fun q12 (fun i => (j : Obj.El (q4
                                                                               (ieval q8 (ieval q13 i)))) → Ticket H (q14 i j)) (fun i x => Legal (q14 i) → Legal x → Card b (q22.port (pi (q14 i)))) (Space.hom q17 Card.space) q367 (fun i =>
                                                                               instLawForallHom) (fun i x => instLawForallHom) (fun i E hw he =>
                                                                               { g := gather (opack fun j => Op.load (plug (channel s j)) (E j).g), x := pack H fun j => Op.act (plug (channel s j))
                                                                                   (E j).x, ok := q327 E hw he, good := q362 E hw he }) q366 :) :); (@plot_fun q7 (fun i => Obj.El (q4 (ieval q8 i)) → q15.Wire) (fun i x => (E : (j : Obj.El
                                                                               (q4 (ieval q8 i))) → Ticket H (x j)) → Legal x → Legal E → Card b (q22.port (pi x))) (Space.hom q17 q6) q370 (fun i => instLawForallHom) (fun i x =>
                                                                               instLawForallHom) (fun i {W} E hw he => { g := gather (opack fun j => Op.load (plug (channel s j)) (E j).g), x := pack H fun j => Op.act (plug (channel s j))
                                                                                                                           (E j).x, ok := q327 E hw he, good := q362 E hw he }) q369 :) :); (@plot_fun q2 (fun i => Scale.Small G (q4 i))
                                                                               (fun i x => {W : Obj.El (q4 i) → q15.Wire} → (E : (j : Obj.El (q4 i)) → Ticket H (W j)) → Legal W → Legal E → Card b (q22.port (pi W))) q11 q373 (fun i =>
                                                                               instLawTrivialSpaceUnit (Scale.Small G (q4 i))) (fun i x => instLawForallHom) (fun i [Scale.Small G (q4 i)] {W} E hw he =>
                                                                               { g := gather (opack fun j => Op.load (plug (channel s j)) (E j).g), x := pack H fun j => Op.act (plug (channel s j))
                                                                                   (E j).x, ok := q327 E hw he, good := q362 E hw he }) q372 :) :);
                                                                               (@plot_fun q1 (fun i => Obj) (fun i x => [Scale.Small G x] → {W : Obj.El x → q15.Wire} → (E : (j : Obj.El x) → Ticket H (W j)) → Legal W → Legal E → Card b
                                                                                  (q22.port (pi W))) q6 (Space.hom q11 q373) (fun i => instLawElInternalSpaceDyn (GermKit.U.standard Type)) (fun i x => instLawForallHom)
                                                                                  (fun i {J} [Scale.Small G J] {W} E hw he => { g := gather (opack fun j => Op.load (plug (channel s j)) (E j).g), x := pack H fun j => Op.act (plug
                                                                                                                                  (channel s j)) (E j).x, ok := q327 E hw he, good := q362 E hw he }) q375 :))

theorem eval_stack (j) :
    H.send (eval W j) (H.stack E hw he).x = plug (channel s j) ⋆ₑ (E j).x :=
  H.pack_eval hw (x := fun i => plug (channel s i) ⋆ₑ (E i).x)
    (by exact fun I => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) × Alphabet.Expr ρ.1.1.2 ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
          (ρ.1.2 ρ.1.1.2) ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) × Alphabet.Op ρ.1.2) (fun ρ => Alphabet.Expr ρ.1.1.2 ρ.1.2) (Transfer.Prog.plot_push
    ((ρ : (_ : PUnit.{1}) × Alphabet) × ρ.2.Target) (fun ρ => Alphabet.Op ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => ρ.2.Target) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
    (fixed Alphabet) Transfer.Prog.empty s) J_1) (Plot.app (H.legal_port J_1) (Plot.app (hw J_1) a))) (Transfer.Prog.plot_read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ => Alphabet.Op ρ.1.1.2) (fun ρ =>
    Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2) (fun ρ => Alphabet.Socket ρ.1.1.2) (fun ρ =>
    Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) J_1) a))) (legal_auto 0 J_1)))) (Plot.app (Plot.app (Card.legal_x J_1) (Plot.app (H.legal_port J_1) (Plot.app (hw J_1) a))) (Plot.app
    (he J_1) a)))) j

/-- Product of subgroups. In the reverse direction, use legal choice of
solutions with distinct nonces, then glue sockets. -/
theorem pts_stack [o.q.Small J] (p : H.Point o (pi W)) :
    p ∈ H.pts (H.stack E hw he) o ↔ ∀ j, H.act (eval W j) p ∈ H.pts (E j) o := by
  let T := H.stack E hw he
  have tests {k} (w : H.Ready o k) :
      H.Silent o (plug k ▷ T.g) ↔
      ∀ j : J, H.Silent o (plug (k.comp (channel s j)) ▷ (E j).g) := by
    simp only [T,stack]
    rw [Silent.gather_plug w]
    exact forall_congr' fun j => by rw [opack_apply (by exact fun I => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) × Finset (Alphabet.Claim ρ.1.2)) (fun ρ =>
                                                          Alphabet.Guard ρ.1.1.2) (fun ρ => Alphabet.Op.load ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Op ρ.2) (fun ρ => Finset (Alphabet.Claim ρ.1.2))
                                      (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Op ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_1)
                                      (Transfer.Prog.plot_read ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ => Alphabet.Op ρ.1.1.2) (fun ρ => Alphabet.post ρ.1.2 ρ.2) (Transfer.Prog.plot_push
                                      ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (legal_auto
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Alphabet) × Type) × ρ.2) (fun ρ =>
                                      Alphabet.Socket ρ.1.1.2) (fun ρ => Alphabet.channel ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Alphabet) × Type) (fun ρ => ρ.2) (legal_auto (Transfer.Prog.push
                                      ((_ : PUnit.{1}) × Alphabet) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty s) J) J_1) a))) (legal_auto 0 J_1))))
                                      (Plot.app (Plot.app (Card.legal_g J_1) (Plot.app (H.legal_port J_1) (Plot.app (hw J_1) a))) (Plot.app (he J_1) a)))),← Op.mul_load,plug_plug]
  have act {k} (w : H.Ready o k) (j) :
      H.act (eval W j) (H.snap o (plug k ⋆ₑ T.x)) =
      H.snap o (plug (k.comp (channel s j)) ⋆ₑ (E j).x) := by
    rw [(w.plays.live T.good).act,← H.plug_send,H.eval_stack,← Op.mul_act,plug_plug]
  constructor
  · intro m j
    obtain ⟨k,w,g,rfl⟩ := mem_pts.mp m
    rw [act w]
    exact plays_mem (E j) (w.comp _).plays ((tests w).mp g j)
  · intro h
    have fin := G.small_hFinite J
    obtain ⟨n,inj⟩ : ∃ n : J ⟶ᵢ ℕˢ, ∀ j j', n j = n j' → j = j' := by
      (suffices q0 : ∀ {J : Type}, Finite J → ∃ (n : J → ℕ), ∀ (j j' : J), n j = n j' → j = j' from (by
          set_option backward.isDefEq.respectTransparency false in
          have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q4 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
            (PUnit.{1}) _ _ _ J _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q40 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i =>
            ℕ) q7 (@Transfer.tr_std q5.stage Type ℕ) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q36 := (fun (q10 : Obj.El (NSA.Arr J (fixed ℕ))) (q11 : Reidx q5.stage)
            (q12 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run i)) → ℕ) (q13 : Rep q11.stage q10 q12) => have q34 := (fun (q14 : Obj.El J) (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q15.run i))))
            (q17 : Rep q15.stage q14 q16) => have q32 := (fun (q18 : Obj.El J) (q19 : Reidx q15.stage) (q20 : (i : ShelfModel.Sample) → q2 (q5.run (q11.run (q15.run (q19.run i))))) (q21 : Rep q19.stage q18 q20) => have q22 := (Rep.reidx
            (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q15) q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q5.run (q11.run (q15.run (q19.run i)))))
            (@Transfer.Prog.models_empty q19.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q23 (@Transfer.tr_std q19.stage Type ℕ) :);
            have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr J (fixed ℕ)) _ q10 _ (fun i => q12 (q15.run (q19.run i))) q24 (Rep.reidx (Rep.reidx q13 q15) q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) J _ q14 _ (fun i => q16 (q19.run i)) q25 (Rep.reidx q17 q19) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (fixed ℕ) q10 q14) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) J _ q18 _ q20 q25 q21 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (fixed ℕ) q10 q18) _ q28 :); have q30 := (Transfer.tr_eq _ _ (ieval q10 q14) (ieval q10 q18) _ _ q27 q29 :);
            (Transfer.tr_arrow _ _ _ _ q30 (@Transfer.tr_eq _ J _ q14 q18 _ q20 (Rep.reidx q17 q19) q21) :) :); (Transfer.tr_all _ _ (fun j' => ieval q10 q14 = ieval q10 j' → q14 = j') (fun i j' => q12 (q15.run i) (q16 i) = q12
            (q15.run i) j' → q16 i = j') (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q15) q32 :) :); (Transfer.tr_all _ _ (fun j => ∀ (j' : Obj.El J), ieval q10 j = ieval q10 j' → j = j') (fun i j => ∀ (j' : q2 (q5.run
            (q11.run i))), q12 i j = q12 i j' → j = j') (Rep.reidx (Rep.reidx q3 q5) q11) q34 :) :); have q37 := (@Transfer.tr_ex q5.stage (NSA.Arr J (fixed ℕ)) (fun i => q2 (q5.run i) → ℕ) (fun n =>
            ∀ (j j' : Obj.El J), ieval n j = ieval n j' → j = j') (fun i n => ∀ (j j' : q2 (q5.run i)), n j = n j' → j = j') q9 q36 :); have q39 := (Transfer.finish _ _ q37 (fun (q38 : ShelfModel.Sample) => q0 (q6 q38)) :);
            (Transfer.doneBase q5.stage _ q39 :) :); (Transfer.dischargeProof _ _ _ fin _ q4 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
          exact Transfer.doneClose _ _ q43); rename_i qc1 qc0; clear J qc1 W E hw he pts_stack qc0 p T tests act h fin; intro J fin)
      let j := Encodable.ofCountable J
      exact ⟨Encodable.encode,fun _ _ h => Encodable.encode_injective h⟩
    obtain ⟨v,lv,y⟩ := legal_owned (lw := by exact fun I => hw I) (lt := by exact fun I => he I)
      (lp := by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_act J_1) (legal_auto (pi W) J_1)) (Plot.app (hw J_1) a)) (Plot.app (Plot.app (Plot.app (Plot.app (Coherent.legal_eval J_1)
                  (legal_auto J J_1)) (plot_proof fun i => K.arity)) (hw J_1)) a)) (legal_auto p J_1)) (ln := by exact fun I => legal_ieval_const n I) E _ h n
    obtain ⟨k,w,c⟩ := Ready.glue (fun j => (v j).socket) (by exact fun I => plot_fun fun J_1 r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Owner ρ.2) (fun ρ => Alphabet.Socket ρ.1.2) (fun ρ =>
                                                               Alphabet.Owner.socket ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Owner ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet)
      (fixed Alphabet) Transfer.Prog.empty s) J_1) (Plot.app (lv J_1) a)))
      (fun j => (y j).2.1) (fun j j' a => Owner.apart (fun e => a (inj j j' (by
        rw [← (y j).1,← (y j').1,e]))))
    refine mem_pts.mpr ⟨k,w,(tests w).mpr (fun j => ?_), Point.tuple_ext hw _ _ (fun j => ?_)⟩
    · rw [c]; exact (y j).2.2.1
    · rw [act w,c]; exact (y j).2.2.2

end

namespace Band
variable {H}

def pi {J : NSA.Obj.{0}} [G.Small J] {W : J → K.Wire}
    (U : ∀ j, H.Band (W j)) : H.Band (Knobs.pi W) :=
  byTop (fun a => ∀ j, H.act (Knobs.eval W j) a ∈ (U j).pts ⊤)

theorem pi_band {J : NSA.Obj.{0}} [G.Small J] {W : J → K.Wire}
    (E : ∀ j, H.Ticket (W j)) (hW : Legal W) (hE : Legal E) :
    pi (fun j => H.band (E j)) = H.band (H.stack E hW hE) :=
  byTop_eq (H.pts_stack E hW hE)

theorem pts_pi {J : NSA.Obj.{0}} [o.q.Small J] [G.Small J] {W : J → K.Wire} (hW : Legal W)
    {U : ∀ j, H.Band (W j)} (hU : Legal U) (a : H.Point o (Knobs.pi W)) :
    a ∈ (pi U).pts o ↔ ∀ j, H.act (Knobs.eval W j) a ∈ (U j).pts o := by
  obtain ⟨E,h,rfl⟩ := present hU
  rw [pi_band E hW h]
  exact H.pts_stack E hW h a

theorem legal_pi : Legal (@pi _ _ _ _ H) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Obj), Plot x → ∀ (x_1 : ∀ (i : Obj.El ↑I), Scale.Small G (x i)), Plot x_1 → ∀ (x_2 : (i : Obj.El ↑I) → Obj.El (x i) → K.Wire), Plot x_2 → ∀ (x_3 : (i : Obj.El ↑I) → (j : Obj.El (x i)) → Band H
    (x_2 i j)), Plot x_3 → Plot fun i => pi (x_3 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j))))
    (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (Plot.reindex a_1 r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex a_2 r_2) x_3 a_3
  refine fun I J hJ sm hsm W hW U hU => (?_ : Plot fun i => pi (U i))
  obtain ⟨E,h,k⟩ := select2 hJ.asLegal (fun i j E => U i j = H.band E) (by
    intro _ _ i hi j hj
    obtain ⟨E,h,k⟩ := present (U := fun p => U (i p) (j p)) (by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.asLegal hU J_1) (Plot.app (hi J_1) a)) (Plot.app (hj J_1) a))
    exact ⟨E,h,congrFun k⟩)
  rw [show U = fun i j => H.band (E i j) from funext fun i => funext (k i)]
  simp only [fun i => pi_band (E i) (hW.legal i) (by exact fun I_1 => Plot.app (h I_1) (legal_auto i I_1))]
  exact Plot.app
          (Plot.app (legal_band I)
            (Plot.app (Plot.app (Plot.app (Coherent.legal_pi I) hJ) (plot_proof fun i => K.arity)) hW))
          (Plot.app
            (Plot.app
              (Plot.app (Plot.app (Plot.app (Plot.app (legal_stack H I) hJ) (plot_proof fun i => sm i)) hW)
                (Plot.app (h I) (plot_id I)))
              (plot_proof fun i => Plot.legal hW i))
            (plot_proof fun i I_1 => Plot.app (h I_1) (legal_auto i I_1)))
