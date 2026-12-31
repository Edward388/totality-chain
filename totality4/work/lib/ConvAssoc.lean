/-
  lib/ConvAssoc.lean — T46 shared library (G2050): the Cauchy product LibConvAnti.conv is commutative, bilinear and
  associative over any commutative ring (pointwise, no funext).

    anti_ext       F = G pointwise ⇒ anti F = anti G
    conv_comm      conv a b T = conv b a T
    conv_ext_l     a = a' pointwise ⇒ conv a b = conv a' b
    conv_add_l     conv (a + a') b = conv a b + conv a' b
    conv_smul_l    conv (s·a) b = s·conv a b
    conv_split     conv a b k = a 0·b k + sR (conv a' b) k        (a' i = a (i+1))
    conv_sR_l      conv (sR a) b (T+1) = conv a b T,  conv (sR a) b 0 = 0
    conv_assoc     conv (conv a b) c T = conv a (conv b c) T
    prodF_ext / prodF_swap / prodF_move / prodF_block / prodF_mid
                   factors of LibConvTrunc.prodF may be reordered (pointwise): blocks commute
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvProd

namespace LibConvAssoc
open DetChain LibRing LibAntiTri LibAntiSym LibConvAnti LibConvTrunc LibConvProd

variable {R : Type} (K : CRing R)

theorem anti_ext : ∀ T (F G : Nat → Nat → R), (∀ j k, F j k = G j k) → anti K F T = anti K G T
  | 0, _, _, h => h 0 0
  | T + 1, F, G, h => by
    show K.add (F 0 (T + 1)) (anti K (fun j k => F (j + 1) k) T) = K.add (G 0 (T + 1)) (anti K (fun j k => G (j + 1) k) T)
    rw [h 0 (T + 1), anti_ext T (fun j k => F (j + 1) k) (fun j k => G (j + 1) k) (fun j k => h (j + 1) k)]

theorem conv_comm (a b : Nat → R) (T : Nat) : conv K a b T = conv K b a T := by
  rw [swap_form K a b T, conv_anti K T b a]
  exact anti_ext K T _ _ (fun j k => by show K.mul (a k) (b j) = K.mul (b j) (a k); generalize a k = x; generalize b j = y; lib_ring)

theorem conv_ext_l (a a' b : Nat → R) (h : ∀ j, a j = a' j) (T : Nat) : conv K a b T = conv K a' b T := by
  rw [conv_comm K a b, conv_comm K a' b]; exact conv_ext_r K b a a' h T

theorem conv_add_l (a a' b : Nat → R) (T : Nat) :
    conv K (fun j => K.add (a j) (a' j)) b T = K.add (conv K a b T) (conv K a' b T) := by
  rw [conv_comm K _ b, conv_add_r K T b a a', conv_comm K b a, conv_comm K b a']

theorem conv_smul_l (s : R) : ∀ T (a b : Nat → R), conv K (fun j => K.mul s (a j)) b T = K.mul s (conv K a b T)
  | 0, a, b => by show K.mul (K.mul s (a 0)) (b 0) = K.mul s (K.mul (a 0) (b 0)); generalize a 0 = x; generalize b 0 = y; lib_ring
  | T + 1, a, b => by
    show K.add (K.mul (K.mul s (a 0)) (b (T + 1))) (conv K (fun i => K.mul s (a (i + 1))) b T)
      = K.mul s (K.add (K.mul (a 0) (b (T + 1))) (conv K (fun i => a (i + 1)) b T))
    rw [conv_smul_l s T (fun i => a (i + 1)) b]
    generalize conv K (fun i => a (i + 1)) b T = X; generalize a 0 = x; generalize b (T + 1) = y; lib_ring

theorem conv_split (a b : Nat → R) : ∀ k,
    conv K a b k = K.add (K.mul (a 0) (b k)) (sR K (conv K (fun i => a (i + 1)) b) k)
  | 0 => by show K.mul (a 0) (b 0) = K.add (K.mul (a 0) (b 0)) K.zero; generalize K.mul (a 0) (b 0) = x; lib_ring
  | _ + 1 => rfl

theorem conv_sR_l (a b : Nat → R) (T : Nat) : conv K (sR K a) b (T + 1) = conv K a b T := by
  rw [conv_comm K (sR K a) b, conv_sR K b a T, conv_comm K b a]

theorem conv_sR_l0 (a b : Nat → R) : conv K (sR K a) b 0 = K.zero := by
  rw [conv_comm K (sR K a) b]; exact conv_sR_zero K b a

/-- **Associativity of the Cauchy product.** -/
theorem conv_assoc (b c : Nat → R) : ∀ T (a : Nat → R), conv K (conv K a b) c T = conv K a (conv K b c) T
  | 0, a => by
    show K.mul (K.mul (a 0) (b 0)) (c 0) = K.mul (a 0) (K.mul (b 0) (c 0))
    generalize a 0 = x; generalize b 0 = y; generalize c 0 = z; lib_ring
  | T + 1, a => by
    rw [conv_ext_l K _ _ c (conv_split K a b) (T + 1),
      conv_add_l K (fun k => K.mul (a 0) (b k)) (sR K (conv K (fun i => a (i + 1)) b)) c (T + 1),
      conv_smul_l K (a 0) (T + 1) b c, conv_sR_l K _ c T, conv_assoc b c T (fun i => a (i + 1))]
    rfl

theorem prodF_ext (l : List (Nat × R)) : ∀ (a a' : Nat → R), (∀ j, a j = a' j) → ∀ t, prodF K a l t = prodF K a' l t := by
  induction l with
  | nil => intro a a' h t; exact h t
  | cons p l ih =>
    intro a a' h t
    exact ih (conv K a (binom1 K p.2 p.1)) (conv K a' (binom1 K p.2 p.1)) (fun j => conv_ext_l K a a' _ h j) t

theorem conv_swap (a b c : Nat → R) (T : Nat) : conv K (conv K a b) c T = conv K (conv K a c) b T := by
  rw [conv_assoc K b c T a, conv_ext_r K a _ _ (fun j => conv_comm K b c j) T, ← conv_assoc K c b T a]

theorem prodF_swap (a : Nat → R) (p q : Nat × R) (l : List (Nat × R)) (t : Nat) :
    prodF K a (p :: q :: l) t = prodF K a (q :: p :: l) t :=
  prodF_ext K l _ _ (fun j => conv_swap K a _ _ j) t

theorem prodF_move (p : Nat × R) (B : List (Nat × R)) : ∀ (a : Nat → R) t, prodF K a (p :: B) t = prodF K a (B ++ [p]) t := by
  induction B with
  | nil => intro a t; rfl
  | cons q B ih =>
    intro a t
    rw [prodF_swap K a p q B t]
    exact ih (conv K a (binom1 K q.2 q.1)) t

theorem prodF_front (p : Nat × R) (B : List (Nat × R)) (a : Nat → R) (t : Nat) :
    prodF K (conv K a (binom1 K p.2 p.1)) B t = conv K (prodF K a B) (binom1 K p.2 p.1) t := by
  have h := prodF_move K p B a t
  rw [prodF_append K B [p] a] at h
  exact h

theorem append_nil' {A : Type} : ∀ (l : List A), l ++ [] = l
  | [] => rfl
  | x :: l => congrArg (List.cons x) (append_nil' l)

/-- **Blocks of factors commute.** -/
theorem prodF_block (B : List (Nat × R)) (X : List (Nat × R)) : ∀ (a : Nat → R) t, prodF K a (X ++ B) t = prodF K a (B ++ X) t := by
  induction X with
  | nil => intro a t; show prodF K a B t = prodF K a (B ++ []) t; rw [append_nil' B]
  | cons p X ih =>
    intro a t
    show prodF K (conv K a (binom1 K p.2 p.1)) (X ++ B) t = prodF K a (B ++ p :: X) t
    rw [ih (conv K a (binom1 K p.2 p.1)) t, prodF_append K B X, prodF_append K B (p :: X)]
    exact prodF_ext K X _ _ (fun j => prodF_front K p B a j) t

/-- move a block X from behind P to the end -/
theorem prodF_mid (P X Rr : List (Nat × R)) (a : Nat → R) (t : Nat) :
    prodF K a (P ++ (X ++ Rr)) t = prodF K a (P ++ (Rr ++ X)) t := by
  rw [prodF_append K P (X ++ Rr), prodF_append K P (Rr ++ X)]
  exact prodF_block K Rr X _ t

end LibConvAssoc

#print axioms LibConvAssoc.conv_comm
#print axioms LibConvAssoc.conv_add_l
#print axioms LibConvAssoc.conv_smul_l
#print axioms LibConvAssoc.conv_split
#print axioms LibConvAssoc.conv_assoc
#print axioms LibConvAssoc.prodF_ext
#print axioms LibConvAssoc.prodF_swap
#print axioms LibConvAssoc.prodF_move
#print axioms LibConvAssoc.prodF_block
#print axioms LibConvAssoc.prodF_mid

#print axioms LibConvAssoc.anti_ext
#print axioms LibConvAssoc.conv_ext_l
#print axioms LibConvAssoc.conv_sR_l
#print axioms LibConvAssoc.conv_sR_l0
#print axioms LibConvAssoc.conv_swap
#print axioms LibConvAssoc.prodF_front
#print axioms LibConvAssoc.append_nil'
