import IntegerFactorization.PrimitivesInhabited

/-!
Coin check of the sampler witnesses (`Model/SamplerWitness.lean`, `Model/IrredF3Witness.lean`).

The witnesses of `Primitives.uniformCapped`, `Primitives.uniformUncapped`, `Primitives.bernoulli`
and `Primitives.irredF3` must draw their randomness through the coin combinators of the cost model,
so that every coin they read is counted. For each definition in `witnessDefs` this check fails (an
error, so `lean` exits with a nonzero status) if

* its value uses a `Comp`-valued constant other than `Comp.coin`, `Comp.bitsDraw`,
  `Comp.capLoop`, `Comp.untilLoop`, `Comp.bind`, `Comp.pure`, `Comp.charge` and the other witness
  definitions (`Comp.untilLoop` runs the attempts of `Comp.capLoop` and reads no coin of its own);
* its value binds a coin sequence `ℕ → Bool` (a raw `fun ω => …` that reads the coins directly).

A self-test runs first: two planted definitions, a raw coin-reading lambda and a use of
`Comp.iterate`, must both be flagged. The `example`s at the end check that the four sampler fields
of `primitivesWitness` are the checked definitions (`rfl`). Run with `scripts/status.sh` (or
`lake env lean scripts/WitnessCoinCheck.lean`).
-/

open Lean Elab Command Meta

namespace WitnessCoinCheck
open IntegerFactorization

/-- The witness definitions: the samplers and every definition of the `Witness` namespace they
use. -/
def witnessDefs : List Name :=
  [``Witness.uniformProp, ``Witness.uniformC, ``Witness.bernoulliOf, ``Witness.bernoulliC,
   ``Witness.uniformUncappedC, ``Witness.decode, ``Witness.encode, ``Witness.rawBits,
   ``Witness.rawOut, ``Witness.irredRaw, ``Witness.irredProp, ``Witness.irredC, ``Witness.irredSet]

/-- The `Comp` combinators a witness may use. -/
def allowedComp : List Name :=
  [``Comp.coin, ``Comp.bitsDraw, ``Comp.capLoop, ``Comp.untilLoop, ``Comp.bind, ``Comp.pure,
   ``Comp.charge]

/-- Whether `ty` (after its binders) is `Comp _`. -/
def returnsComp (ty : Expr) : Bool :=
  ty.getForallBody.getAppFn.constName? == some ``Comp

/-- Whether `ty` is `ℕ → Bool` (a coin sequence). -/
def isCoinSeq (ty : Expr) : Bool :=
  match ty with
  | .forallE _ (.const ``Nat []) (.const ``Bool []) _ => true
  | _ => false

/-- The number of `fun (ω : ℕ → Bool) => …` binders in `e`. -/
partial def coinBinders (e : Expr) : Nat :=
  match e with
  | .lam _ t b _ => (if isCoinSeq t then 1 else 0) + coinBinders t + coinBinders b
  | .forallE _ t b _ => coinBinders t + coinBinders b
  | .letE _ t v b _ => coinBinders t + coinBinders v + coinBinders b
  | .app f a => coinBinders f + coinBinders a
  | .mdata _ b => coinBinders b
  | .proj _ _ b => coinBinders b
  | _ => 0

/-- The violations of the definition `n`, checked as one of the definitions `defs`. -/
def check (env : Environment) (defs : List Name) (n : Name) : Array String := Id.run do
  let some ci := env.find? n | return #[s!"{n}: not found"]
  let some v := ci.value? | return #[s!"{n}: no value"]
  let mut bad : Array String := #[]
  for c in v.getUsedConstants do
    if let some cci := env.find? c then
      if returnsComp cci.type && !(allowedComp.contains c) && !(defs.contains c) then
        bad := bad.push s!"{n}: uses Comp-valued {c}"
  if coinBinders v > 0 then bad := bad.push s!"{n}: binds a coin sequence (reads ω directly)"
  return bad

/-- The violations of all of `defs`. -/
def checkAll (env : Environment) (defs : List Name) : Array String :=
  defs.foldl (fun acc n => acc ++ check env defs n) #[]

/-! ### Self-test: planted defects -/

/-- A planted sampler that reads the coin sequence directly. -/
def plantRaw : Comp (Option ℕ) := fun ω => some (some (if ω 0 then 1 else 0), ⟨0, 0⟩)
/-- A planted sampler that uses a combinator outside the allowed list. -/
noncomputable def plantIter : Comp ℕ := Comp.iterate (fun (_ : Unit) (r : ℕ) => Comp.pure r) [] 0

elab "#coin_check_selftest" : command => do
  let env ← getEnv
  let raw := check env [``plantRaw] ``plantRaw
  let iter := check env [``plantIter] ``plantIter
  if raw.any (·.endsWith "binds a coin sequence (reads ω directly)") &&
      iter.any (·.endsWith s!"uses Comp-valued {``Comp.iterate}") then
    logInfo "coin check self-test: raw coin read and Comp.iterate flagged"
  else
    logError m!"coin check self-test failed: plantRaw gave {raw}, plantIter gave {iter}"

#coin_check_selftest

/-! ### The check of the witnesses -/

elab "#coin_check" : command => do
  let env ← getEnv
  for n in witnessDefs do
    let some ci := env.find? n | continue
    let used := ci.value!.getUsedConstants.filter fun c =>
      match env.find? c with
      | some cci => returnsComp cci.type
      | none => false
    logInfo m!"{n}: Comp-valued constants used: {used.toList}"
  let bad := checkAll env witnessDefs
  if bad.isEmpty then
    logInfo m!"coin check: {witnessDefs.length} witness definitions read coins only through \
      {allowedComp}"
  else logError m!"coin check failed:\n{"\n".intercalate bad.toList}"

#coin_check

end WitnessCoinCheck

open IntegerFactorization in
/-- The fields of `primitivesWitness` are the checked definitions. -/
example (Ci C : ℕ) (hC : 6 * Ci + 12 ≤ C) (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    ((primitivesWitness Ci C hC).uniformCapped K T hK hT).1 = Witness.uniformC K T := rfl
open IntegerFactorization in
example (Ci C : ℕ) (hC : 6 * Ci + 12 ≤ C) (K : ℕ) (hK : 1 ≤ K) :
    ((primitivesWitness Ci C hC).uniformUncapped K hK).1 = Witness.uniformUncappedC K := rfl
open IntegerFactorization in
example (Ci C : ℕ) (hC : 6 * Ci + 12 ≤ C) (P Q T : ℕ) (h1 : P ≤ Q) (hQ : 1 ≤ Q) (hT : 1 ≤ T) :
    ((primitivesWitness Ci C hC).bernoulli P Q T h1 hQ hT).1 = Witness.bernoulliC P Q T := rfl
open IntegerFactorization in
example (Ci C : ℕ) (hC : 6 * Ci + 12 ≤ C) (d T : ℕ) (hd : 3 ≤ d) (ho : Odd d) :
    ((primitivesWitness Ci C hC).irredF3 d T hd ho).1 = Witness.irredC Ci d T := rfl
