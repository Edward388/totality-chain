/-
  lang/BaseChangeLocal — T43, cycle 113 (functoriality, local): base change to the unramified quadratic extension.

  At a prime inert in a quadratic extension, base change sends Satake data (α_i) to (α_i²) — the Frobenius of the residue
  field 𝔽_{p²} is Frob_p². Its Satake polynomial Π(1 − α_i² X) depends only on the elementary symmetric functions e_k:
    bc2_poly   GL2: 1 − (t² − 2d) X + d² X²
    bc3_poly   GL3: 1 − (e₁² − 2e₂) X + (e₂² − 2e₁e₃) X² − e₃² X³
    bc4_poly   GL4: 1 − (e₁² − 2e₂) X + (e₂² − 2e₁e₃ + 2e₄) X² − (e₃² − 2e₂e₄) X³ + e₄² X⁴
  For GL2 the first coefficient is a(𝔽_{p²}) = a_p² − 2p (with d = p) — the identity proved for the CM curves at every
  prime (EveryPrime, EveryPrime3, FamilyHD). Checked first on 200 random integer quadruples.

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.TensorLocal

namespace BaseChangeLocal

open GLnLocal

variable {R : Type} (K : DetChain.CRing R)

theorem bc2_poly (α β : R) : ∀ k, cf K [K.mul α α, K.mul β β] k =
    (match k with
     | 0 => K.one
     | 1 => K.neg (K.add (K.mul (K.add α β) (K.add α β)) (K.neg (K.add (K.mul α β) (K.mul α β))))
     | 2 => K.mul (K.mul α β) (K.mul α β)
     | _ + 3 => K.zero)
  | 0 => by
    show K.one = K.one
    lib_ring
  | 1 => by
    show K.add (K.add (K.zero) (K.neg (K.mul (K.mul β β) (K.one)))) (K.neg (K.mul (K.mul α α) (K.one))) = K.neg (K.add (K.mul (K.add α β) (K.add α β)) (K.neg (K.add (K.mul α β) (K.mul α β))))
    lib_ring
  | 2 => by
    show K.add (K.add (K.zero) (K.neg (K.mul (K.mul β β) (K.zero)))) (K.neg (K.mul (K.mul α α) (K.add (K.zero) (K.neg (K.mul (K.mul β β) (K.one)))))) = K.mul (K.mul α β) (K.mul α β)
    lib_ring
  | k + 3 => by
    show K.add (K.add (K.zero) (K.neg (K.mul (K.mul β β) (K.zero)))) (K.neg (K.mul (K.mul α α) (K.add (K.zero) (K.neg (K.mul (K.mul β β) (K.zero)))))) = K.zero
    lib_ring

theorem bc3_poly (a b c : R) : ∀ k, cf K [K.mul a a, K.mul b b, K.mul c c] k =
    (match k with
     | 0 => K.one
     | 1 => K.neg (K.add (K.mul (K.add (K.add a b) c) (K.add (K.add a b) c)) (K.neg (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul b c)) (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul b c)))))
     | 2 => K.add (K.mul (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul b c)) (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul b c))) (K.neg (K.add (K.mul (K.add (K.add a b) c) (K.mul (K.mul a b) c)) (K.mul (K.add (K.add a b) c) (K.mul (K.mul a b) c))))
     | 3 => K.neg (K.mul (K.mul (K.mul a b) c) (K.mul (K.mul a b) c))
     | _ + 4 => K.zero)
  | 0 => by
    show K.one = K.one
    lib_ring
  | 1 => by
    show K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.one)))) (K.neg (K.mul (K.mul b b) (K.one)))) (K.neg (K.mul (K.mul a a) (K.one))) = K.neg (K.add (K.mul (K.add (K.add a b) c) (K.add (K.add a b) c)) (K.neg (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul b c)) (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul b c)))))
    lib_ring
  | 2 => by
    show K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.zero)))) (K.neg (K.mul (K.mul b b) (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.one))))))) (K.neg (K.mul (K.mul a a) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.one)))) (K.neg (K.mul (K.mul b b) (K.one)))))) = K.add (K.mul (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul b c)) (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul b c))) (K.neg (K.add (K.mul (K.add (K.add a b) c) (K.mul (K.mul a b) c)) (K.mul (K.add (K.add a b) c) (K.mul (K.mul a b) c))))
    lib_ring
  | 3 => by
    show K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.zero)))) (K.neg (K.mul (K.mul b b) (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.zero))))))) (K.neg (K.mul (K.mul a a) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.zero)))) (K.neg (K.mul (K.mul b b) (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.one))))))))) = K.neg (K.mul (K.mul (K.mul a b) c) (K.mul (K.mul a b) c))
    lib_ring
  | k + 4 => by
    show K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.zero)))) (K.neg (K.mul (K.mul b b) (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.zero))))))) (K.neg (K.mul (K.mul a a) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.zero)))) (K.neg (K.mul (K.mul b b) (K.add (K.zero) (K.neg (K.mul (K.mul c c) (K.zero))))))))) = K.zero
    lib_ring

theorem bc4_poly (a b c d : R) : ∀ k, cf K [K.mul a a, K.mul b b, K.mul c c, K.mul d d] k =
    (match k with
     | 0 => K.one
     | 1 => K.neg (K.add (K.mul (K.add (K.add (K.add a b) c) d) (K.add (K.add (K.add a b) c) d)) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)) (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)))))
     | 2 => K.add (K.add (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)) (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d))) (K.neg (K.add (K.mul (K.add (K.add (K.add a b) c) d) (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d))) (K.mul (K.add (K.add (K.add a b) c) d) (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d)))))) (K.add (K.mul (K.mul (K.mul a b) c) d) (K.mul (K.mul (K.mul a b) c) d))
     | 3 => K.neg (K.add (K.mul (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d)) (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d))) (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)) (K.mul (K.mul (K.mul a b) c) d)) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)) (K.mul (K.mul (K.mul a b) c) d)))))
     | 4 => K.mul (K.mul (K.mul (K.mul a b) c) d) (K.mul (K.mul (K.mul a b) c) d)
     | _ + 5 => K.zero)
  | 0 => by
    show K.one = K.one
    lib_ring
  | 1 => by
    show K.add (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.one)))) (K.neg (K.mul (K.mul c c) (K.one)))) (K.neg (K.mul (K.mul b b) (K.one)))) (K.neg (K.mul (K.mul a a) (K.one))) = K.neg (K.add (K.mul (K.add (K.add (K.add a b) c) d) (K.add (K.add (K.add a b) c) d)) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)) (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)))))
    lib_ring
  | 2 => by
    show K.add (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.one))))))) (K.neg (K.mul (K.mul b b) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.one)))) (K.neg (K.mul (K.mul c c) (K.one))))))) (K.neg (K.mul (K.mul a a) (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.one)))) (K.neg (K.mul (K.mul c c) (K.one)))) (K.neg (K.mul (K.mul b b) (K.one)))))) = K.add (K.add (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)) (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d))) (K.neg (K.add (K.mul (K.add (K.add (K.add a b) c) d) (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d))) (K.mul (K.add (K.add (K.add a b) c) d) (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d)))))) (K.add (K.mul (K.mul (K.mul a b) c) d) (K.mul (K.mul (K.mul a b) c) d))
    lib_ring
  | 3 => by
    show K.add (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero))))))) (K.neg (K.mul (K.mul b b) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.one)))))))))) (K.neg (K.mul (K.mul a a) (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.one))))))) (K.neg (K.mul (K.mul b b) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.one)))) (K.neg (K.mul (K.mul c c) (K.one))))))))) = K.neg (K.add (K.mul (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d)) (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d))) (K.neg (K.add (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)) (K.mul (K.mul (K.mul a b) c) d)) (K.mul (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)) (K.mul (K.mul (K.mul a b) c) d)))))
    lib_ring
  | 4 => by
    show K.add (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero))))))) (K.neg (K.mul (K.mul b b) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))))))))) (K.neg (K.mul (K.mul a a) (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero))))))) (K.neg (K.mul (K.mul b b) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.one)))))))))))) = K.mul (K.mul (K.mul (K.mul a b) c) d) (K.mul (K.mul (K.mul a b) c) d)
    lib_ring
  | k + 5 => by
    show K.add (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero))))))) (K.neg (K.mul (K.mul b b) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))))))))) (K.neg (K.mul (K.mul a a) (K.add (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero))))))) (K.neg (K.mul (K.mul b b) (K.add (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))) (K.neg (K.mul (K.mul c c) (K.add (K.zero) (K.neg (K.mul (K.mul d d) (K.zero)))))))))))) = K.zero
    lib_ring

end BaseChangeLocal

#print axioms BaseChangeLocal.bc2_poly
#print axioms BaseChangeLocal.bc3_poly
#print axioms BaseChangeLocal.bc4_poly
