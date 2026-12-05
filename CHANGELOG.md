# Changelog

## Unreleased

* `numbersFit_compress` and `numbersFit_pretty` reduce the digit limit on printed text to `numbersWithin`, a check on the value.

## [0.5.0] - 2026-12-04

* Breaking: deriving a codec now refuses a type whose fields would share a JSON name, such as `x` and `x?`, rather than writing an object with a repeated name.
* Breaking: decoders, accessors and path operations fail with a `DecodeError` listing every problem at its path, in place of a `String`.
* Breaking: `parseTagged`, `parseCtorFields` and `ctorField?` are replaced by `field?`, `tagOnly?`, `payload?`, `positional?` and `element?`.
* Breaking: `option_some_roundTrip`, `prod_roundTrip`, `array_roundTrip` and `list_roundTrip` ask only that the values they hold round trip, not every value of the type.
* `@[json_deny_unknown_fields]` makes a derived decoder refuse a field its type does not have.
* `LawfulJson` and `WireJson` classes for codec round trips, with instances for the core types and the trip through text for any type that has both.
* `deriving LawfulJson, WireJson` proves the laws of a derived codec, recursive types included.
* Theorems characterising `maxNumberDigits` exactly: completeness and the round trip hold under the limit for text whose numbers fit it, and nothing accepted breaks it.
* Deriving a codec for a recursive structure no longer fails to prove the encoder terminates, and an optional field may now hold the structure itself.
* Deriving a codec for a structure that extends another no longer fails to find the inherited fields.

## [0.4.0] - 2026-11-23

* Breaking: requires Lean 4.36.0; move to `leanprover/lean4:v4.36.0` to use this release.

## [0.3.1] - 2026-10-18

* Chore: bump dependencies
* Update the core library, deriving package, tests, and benchmarks for Lean 4.34.0; the optional LeanIO adapter is not included.

## [0.3.0] - 2026-08-31

* Coercions from `Nat` and `Int` to `Json` and to `Number`

## [0.2.1] - 2026-08-30

* A doc comment on every theorem, saying what it establishes and reading its statement back term by term

## [0.2.0] - 2026-08-29

* A LeanIO adapter, in `leanio/`, which makes any type with a `Json.ToJson` or `Json.FromJson` instance usable as a request body or a response

## [0.1.0] - 2026-08-20

Initial release.
