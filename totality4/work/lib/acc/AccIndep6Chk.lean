/-
  lib/acc/AccIndep6Chk.lean — T46 shared library, P vs NP cell 5' (round 1236, finite part of AccIndep6).
  Inputs that pairwise share no gate add independent steps d_i (mod 6) to the number of gates on. chk6: for every
  base count k mod 4 and every six steps in Z/6, some value mod 6 is reached by two subsets whose second count bits
  differ (so a top reading the gate count mod 6 cannot compute the bit); chk5: five steps do not always conflict.
  Reachability is tracked as subsets of Z/6 per count mod 4 (structures of Bools, no bitwise Nat operations).
  Lean 4 core only, kernel decision, no axioms.
-/
namespace LibAccIndep6Chk

/-- A subset of Z/6 as six bits. -/
structure B6 where
  (a0 a1 a2 a3 a4 a5 : Bool)

/-- Shift every element by +1 mod 6. -/
def rot1 (b : B6) : B6 := ⟨b.a5, b.a0, b.a1, b.a2, b.a3, b.a4⟩

/-- Shift by +d mod 6. -/
def rotN : Nat → B6 → B6
  | 0, b => b
  | d + 1, b => rot1 (rotN d b)

def orB (b c : B6) : B6 := ⟨b.a0 || c.a0, b.a1 || c.a1, b.a2 || c.a2, b.a3 || c.a3, b.a4 || c.a4, b.a5 || c.a5⟩

/-- The two subsets meet. -/
def meet (b c : B6) : Bool :=
  (b.a0 && c.a0) || (b.a1 && c.a1) || (b.a2 && c.a2) || (b.a3 && c.a3) || (b.a4 && c.a4) || (b.a5 && c.a5)

/-- Reachable values mod 6, split by the number of ones mod 4. -/
structure St where
  (c0 c1 c2 c3 : B6)

/-- Add one more input with step d: (value, count) also reaches (value + d, count + 1). -/
def step (s : St) (d : Nat) : St :=
  ⟨orB s.c0 (rotN d s.c3), orB s.c1 (rotN d s.c0), orB s.c2 (rotN d s.c1), orB s.c3 (rotN d s.c2)⟩

/-- For base count k mod 4 (k = 0, 1, 2, 3) some value mod 6 is reached by counts with different second count
    bits (the bit of k + c is 1 exactly when (k + c) mod 4 is 2 or 3). -/
def conf0 (s : St) : Bool := meet (orB s.c2 s.c3) (orB s.c0 s.c1)
def conf1 (s : St) : Bool := meet (orB s.c1 s.c2) (orB s.c3 s.c0)
def conf2 (s : St) : Bool := meet (orB s.c0 s.c1) (orB s.c2 s.c3)
def conf3 (s : St) : Bool := meet (orB s.c3 s.c0) (orB s.c1 s.c2)

/-- Every choice of the remaining n steps (each in 0..5) leads to a conflict for every base count. -/
def allC : Nat → St → Bool
  | 0, s => conf0 s && conf1 s && conf2 s && conf3 s
  | n + 1, s => allC n (step s 0) && allC n (step s 1) && allC n (step s 2) && allC n (step s 3) &&
      allC n (step s 4) && allC n (step s 5)

def e6 : B6 := ⟨false, false, false, false, false, false⟩

/-- Start: value 0 reached with zero ones. -/
def st0 : St := ⟨⟨true, false, false, false, false, false⟩, e6, e6, e6⟩

/-- **chk6.** Six inputs: every step pattern and every base count give a conflict. -/
theorem chk6 : allC 6 st0 = true := by decide +kernel

/-- Five inputs do not always conflict (6 is sharp). -/
theorem chk5 : allC 5 st0 = false := by decide +kernel

end LibAccIndep6Chk

#print axioms LibAccIndep6Chk.chk6
#print axioms LibAccIndep6Chk.chk5
