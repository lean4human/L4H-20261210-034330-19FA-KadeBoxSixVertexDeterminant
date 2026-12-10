-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.StatisticalMechanics.VertexModels.KadeBoxBoundaryRefutation

open scoped BigOperators
open D5.S3.StatisticalMechanics.VertexModels.KadeBoxBoundaryRefutation

private def horizontalArrowEquiv : KadeBox.HArrow ≃ HArrow where
  toFun
    | .left => .left
    | .right => .right
  invFun
    | .left => .left
    | .right => .right
  left_inv h := by cases h <;> rfl
  right_inv h := by cases h <;> rfl

private def verticalArrowEquiv : KadeBox.VArrow ≃ VArrow where
  toFun
    | .up => .up
    | .down => .down
  invFun
    | .up => .up
    | .down => .down
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v <;> rfl

private def arrowConfigurationEquiv {I J A B : Type*} (e : A ≃ B) :
    (I → J → A) ≃ (I → J → B) where
  toFun h i j := e (h i j)
  invFun h i j := e.symm (h i j)
  left_inv h := by
    funext i j
    exact e.symm_apply_apply (h i j)
  right_inv h := by
    funext i j
    exact e.apply_symm_apply (h i j)

private theorem arrowConfigurationEquiv_apply {I J A B : Type*} (e : A ≃ B)
    (h : I → J → A) (i : I) (j : J) :
    arrowConfigurationEquiv e h i j = e (h i j) :=
  rfl

private theorem vertexWeight_eq (p t : ℂ) (hl hr : KadeBox.HArrow)
    (vt vb : KadeBox.VArrow) :
    vertexWeight p t (horizontalArrowEquiv hl) (horizontalArrowEquiv hr)
      (verticalArrowEquiv vt) (verticalArrowEquiv vb) = KadeBox.vertexWeight p t hl hr vt vb := by
  cases hl <;> cases hr <;> cases vt <;> cases vb <;> rfl

private theorem leftWall_eq (p x ξ : ℂ) (u d : KadeBox.HArrow) :
    leftWall p x ξ (horizontalArrowEquiv u) (horizontalArrowEquiv d) = KadeBox.leftWall p x ξ u d := by
  cases u <;> cases d <;> rfl

private theorem rightWall_eq (p x ξ : ℂ) (u d : KadeBox.HArrow) :
    rightWall p x ξ (horizontalArrowEquiv u) (horizontalArrowEquiv d) = KadeBox.rightWall p x ξ u d := by
  cases u <;> cases d <;> rfl

private theorem topWall_eq (p y ξ : ℂ) (l r : KadeBox.VArrow) :
    topWall p y ξ (verticalArrowEquiv l) (verticalArrowEquiv r) = KadeBox.topWall p y ξ l r := by
  cases l <;> cases r <;> rfl

private theorem bottomWall_eq (p y ξ : ℂ) (l r : KadeBox.VArrow) :
    bottomWall p y ξ (verticalArrowEquiv l) (verticalArrowEquiv r) = KadeBox.bottomWall p y ξ l r := by
  cases l <;> cases r <;> rfl

private theorem partition_eq (M : ℕ) (p : ℂ) (xs ys : Fin M → ℂ)
    (ξL ξU ξR ξD : ℂ) :
    KadeBox.Z M p xs ys ξL ξU ξR ξD = Z M p xs ys ξL ξU ξR ξD := by
  unfold KadeBox.Z Z
  refine Fintype.sum_equiv (arrowConfigurationEquiv horizontalArrowEquiv) _ _ ?_
  intro h
  refine Fintype.sum_equiv (arrowConfigurationEquiv verticalArrowEquiv) _ _ ?_
  intro v
  simp only [arrowConfigurationEquiv_apply, leftWall_eq, rightWall_eq, topWall_eq, bottomWall_eq,
    vertexWeight_eq] <;> rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.StatisticalMechanics.VertexModels.KadeBoxBoundaryRefutation.result
  intro M p xs ys ξL ξU ξR ξD hp hL hU hR hD hx hy hxy hW hpairs
  rw [← partition_eq]
  exact h M p xs ys ξL ξU ξR ξD hp hL hU hR hD hx hy hxy hW hpairs
