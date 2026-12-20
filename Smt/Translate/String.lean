/-
Copyright (c) 2021-2022 by the authors listed in the file AUTHORS and their
institutional affiliations. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdalrhman Mohamed, Wojciech Nawrocki
-/

module

public import Smt.Recognizers
public meta import Smt.Recognizers
public import Smt.Translate
public meta import Smt.Translate

public meta section

namespace Smt.Translate.String

open Lean Expr
open Translator Term

private def mkString : Expr :=
  .const ``String []

@[smt_translate] def translateType : Translator := fun e => match e with
  | .const ``String _ => return symbolT "String"
  | _                 => return none

@[smt_translate] def translateInt : Translator := fun e => do
  if let some s := e.app1? ``String.length then
    return appT (symbolT "str.len") (← applyTranslators! s)
  else
    return none

@[smt_translate] def translateString : Translator := fun e => do
  if let .lit (.strVal s) := e then
    return literalT s!"\"{s}\""
  else if e.isAppOfArity ``String.replace 10 then
    let #[_, _, _, _, _, _, x, y, _, z] := e.getAppArgsN 10 | return none
    return mkApp3 (symbolT "str.replace_all") (← applyTranslators! x) (← applyTranslators! y) (← applyTranslators! z)
  else if let some (x, y) := e.hAppendOf? mkString mkString then
    return mkApp2 (symbolT "str.++") (← applyTranslators! x) (← applyTranslators! y)
  else
    return none

/-- The Boolean comparisons defined in `Smt.Reconstruct.String.Core`. SMT-LIB has no `str.>` and
`str.>=`, so `x.bgt y` and `x.bge y` are translated with the arguments swapped. -/
@[smt_translate] def translateBool : Translator := fun e => do
  if let some (x, y) := e.app2? `String.blt then
    return mkApp2 (symbolT "str.<") (← applyTranslators! x) (← applyTranslators! y)
  else if let some (x, y) := e.app2? `String.ble then
    return mkApp2 (symbolT "str.<=") (← applyTranslators! x) (← applyTranslators! y)
  else if let some (x, y) := e.app2? `String.bgt then
    return mkApp2 (symbolT "str.<") (← applyTranslators! y) (← applyTranslators! x)
  else if let some (x, y) := e.app2? `String.bge then
    return mkApp2 (symbolT "str.<=") (← applyTranslators! y) (← applyTranslators! x)
  else
    return none

end Smt.Translate.String
