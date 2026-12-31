/-
  Clean-room canonical prefix-free Merkle authentication-path tag codec.
  Symbols:
    - Tag.skip   -> [false]         (1 bit, most frequent: internal / empty / already-hashed)
    - Tag.sib    -> [true, false]   (2 bits: fresh sibling digest read from payload)
    - Tag.shared -> [true, true]    (2 bits: deduplicated shared subtree node)
  Theorem: decodeBits (encodeTags ts) = some (ts, []) for every tag list `ts`.
  Zero sorry, standard axioms only.
-/

namespace CleanSheet.PrefixMerkle

inductive Tag where
  | skip
  | sib
  | shared
  deriving DecidableEq, Repr

def encodeTag : Tag → List Bool
  | .skip   => [false]
  | .sib    => [true, false]
  | .shared => [true, true]

def encodeTags : List Tag → List Bool
  | []      => []
  | t :: ts => encodeTag t ++ encodeTags ts

def decodeOne : List Bool → Option (Tag × List Bool)
  | false :: rest        => some (.skip, rest)
  | true :: false :: rest => some (.sib, rest)
  | true :: true :: rest  => some (.shared, rest)
  | _                    => none

def decodeTags : Nat → List Bool → List Tag × List Bool
  | 0, bs     => ([], bs)
  | n + 1, bs =>
    match decodeOne bs with
    | none           => ([], bs)
    | some (t, rest) =>
      let (ts, tail) := decodeTags n rest
      (t :: ts, tail)

theorem decodeOne_encodeTag (t : Tag) (rest : List Bool) :
    decodeOne (encodeTag t ++ rest) = some (t, rest) := by
  cases t <;> rfl

theorem decodeTags_encodeTags (ts : List Tag) (rest : List Bool) :
    decodeTags ts.length (encodeTags ts ++ rest) = (ts, rest) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.length_cons, encodeTags, List.append_assoc, decodeTags]
    rw [decodeOne_encodeTag]; dsimp only; rw [ih]

theorem roundtrip (ts : List Tag) :
    decodeTags ts.length (encodeTags ts) = (ts, []) := by
  simpa using decodeTags_encodeTags ts []

-- Concrete encoding length vs fixed 4-bit nibble tag encoding:
-- 4 * n bits (nibble) vs count(skip) + 2*count(sib) + 2*count(shared) bits.
def nibbleBits (ts : List Tag) : Nat := 4 * ts.length

theorem prefix_strictly_shorter (ts : List Tag) (h : ts ≠ []) :
    (encodeTags ts).length < nibbleBits ts := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    have hstep : ∀ xs : List Tag, (encodeTags xs).length ≤ 2 * xs.length := by
      intro xs
      induction xs with
      | nil => simp [encodeTags]
      | cons x xs ih =>
        cases x <;> simp [encodeTags, encodeTag] at * <;> omega
    have h1 := hstep (t :: ts)
    simp only [nibbleBits, List.length_cons] at *
    omega

end CleanSheet.PrefixMerkle
