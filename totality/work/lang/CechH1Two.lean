/-
  lang/CechH1Two — LGL Shimura step, piece E3 (Čech H^1 of the structure sheaf vanishes on a cover by two basic
  opens). If a f + b g = 1, every power pair is again a partition of unity: for u = a f, s = b g,
      (u + s)^(k+l) = A u^k + B s^l   for some A, B                       (pow_split, double induction)
  so A a^k f^k + B b^l g^l = 1 (pow_partition). A Čech 1-cochain on D(f) ∩ D(g) = D(fg) is y / (fg)^k; with
  A' f^k + B' g^k = 1 the sections s_1 = y B' / f^k on D(f) and s_2 = − y A' / g^k on D(g) satisfy
      s_1 g^k − s_2 f^k = y,  i.e.  s_1 / f^k − s_2 / g^k = y / (fg)^k     (h1_vanish)
  so every 1-cocycle is a coboundary: Ȟ^1({D(f), D(g)}, O) = 0, the case of lang/CechCone without a piece equal to X.
    pow_split, pow_partition, h1_vanish
  Lean 4 core plus lang/ZarSepN; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.ZarSepN

namespace CechH1Two

open DetChain LibRing FrobTrace2 ZarSepN

section
variable {R : Type} (K : CRing R)

/-- **(u + s)^(k+l) = A u^k + B s^l.** -/
theorem pow_split (u s : R) : ∀ k l, Exists fun A : R => Exists fun B : R =>
    powR K (K.add u s) (k + l) = K.add (K.mul A (powR K u k)) (K.mul B (powR K s l))
  | 0, l => ⟨powR K (K.add u s) (0 + l), K.zero, by
      show powR K (K.add u s) (0 + l) = K.add (K.mul (powR K (K.add u s) (0 + l)) K.one) (K.mul K.zero (powR K s l))
      lib_ring⟩
  | k + 1, l => by
    induction l with
    | zero =>
      exact ⟨K.zero, powR K (K.add u s) (k + 1 + 0), by
        show powR K (K.add u s) (k + 1 + 0)
          = K.add (K.mul K.zero (powR K u (k + 1))) (K.mul (powR K (K.add u s) (k + 1 + 0)) K.one)
        lib_ring⟩
    | succ l ih =>
      obtain ⟨A1, B1, h1⟩ := pow_split u s k (l + 1)
      obtain ⟨A2, B2, h2⟩ := ih
      refine ⟨K.add A1 (K.mul A2 s), K.add (K.mul B1 u) B2, ?_⟩
      have e : k + 1 + (l + 1) = (k + (l + 1)) + 1 := by lib_nat
      have e2 : k + 1 + l = k + (l + 1) := by lib_nat
      rw [e2] at h2
      show powR K (K.add u s) (k + 1 + (l + 1)) = K.add (K.mul (K.add A1 (K.mul A2 s)) (powR K u (k + 1)))
        (K.mul (K.add (K.mul B1 u) B2) (powR K s (l + 1)))
      rw [e]
      show K.mul (K.add u s) (powR K (K.add u s) (k + (l + 1))) = K.add (K.mul (K.add A1 (K.mul A2 s)) (K.mul u (powR K u k)))
        (K.mul (K.add (K.mul B1 u) B2) (powR K s (l + 1)))
      have hsplit : K.mul (K.add u s) (powR K (K.add u s) (k + (l + 1)))
          = K.add (K.mul u (powR K (K.add u s) (k + (l + 1)))) (K.mul s (powR K (K.add u s) (k + (l + 1)))) := by lib_ring
      rw [hsplit]
      have hu : K.mul u (powR K (K.add u s) (k + (l + 1)))
          = K.add (K.mul A1 (K.mul u (powR K u k))) (K.mul (K.mul B1 u) (powR K s (l + 1))) := by
        rw [h1]
        lib_ring
      have hs : K.mul s (powR K (K.add u s) (k + (l + 1)))
          = K.add (K.mul (K.mul A2 s) (powR K u (k + 1))) (K.mul B2 (K.mul s (powR K s l))) := by
        rw [h2]
        lib_ring
      rw [hu, hs]
      show K.add (K.add (K.mul A1 (K.mul u (powR K u k))) (K.mul (K.mul B1 u) (K.mul s (powR K s l))))
          (K.add (K.mul (K.mul A2 s) (K.mul u (powR K u k))) (K.mul B2 (K.mul s (powR K s l))))
        = K.add (K.mul (K.add A1 (K.mul A2 s)) (K.mul u (powR K u k)))
          (K.mul (K.add (K.mul B1 u) B2) (K.mul s (powR K s l)))
      lib_ring

/-- **a f + b g = 1 gives A f^k + B g^l = 1.** -/
theorem pow_partition (f g a b : R) (h1 : K.add (K.mul a f) (K.mul b g) = K.one) (k l : Nat) :
    Exists fun A : R => Exists fun B : R => K.add (K.mul A (powR K f k)) (K.mul B (powR K g l)) = K.one := by
  obtain ⟨A, B, h⟩ := pow_split K (K.mul a f) (K.mul b g) k l
  refine ⟨K.mul A (powR K a k), K.mul B (powR K b l), ?_⟩
  rw [h1, powR_one K (k + l), powR_mul K a f k, powR_mul K b g l] at h
  rw [h]
  lib_ring

/-- **every Čech 1-cochain y / (fg)^k on D(fg) is s_1 / f^k − s_2 / g^k.** -/
theorem h1_vanish (f g a b : R) (h1 : K.add (K.mul a f) (K.mul b g) = K.one) (k : Nat) (y : R) :
    Exists fun s1 : R => Exists fun s2 : R =>
      K.add (K.mul s1 (powR K g k)) (K.neg (K.mul s2 (powR K f k))) = y := by
  obtain ⟨A, B, h⟩ := pow_partition K f g a b h1 k k
  refine ⟨K.mul y B, K.neg (K.mul y A), ?_⟩
  have e : y = K.mul y (K.add (K.mul A (powR K f k)) (K.mul B (powR K g k))) := by
    rw [h]
    lib_ring
  exact (show K.add (K.mul (K.mul y B) (powR K g k)) (K.neg (K.mul (K.neg (K.mul y A)) (powR K f k)))
      = K.mul y (K.add (K.mul A (powR K f k)) (K.mul B (powR K g k))) by lib_ring).trans e.symm

end

end CechH1Two

#print axioms CechH1Two.pow_split
#print axioms CechH1Two.pow_partition
#print axioms CechH1Two.h1_vanish
