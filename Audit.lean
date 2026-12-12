import CubeSite
import GlueDiagonal

-- The three-element interval and face operations, Section 2
#check CubeSite.lattice
#check CubeSite.monotone
#check CubeSite.faces
#check CubeSite.allFaces
#check CubeSite.cylinder

-- Universe diagonal and incompatible reductions, Section 8
#check GlueDiagonal.allTypes
#check GlueDiagonal.impossible
#check CubeSite.noIntervalForall

#print axioms CubeSite.lattice
#print axioms CubeSite.monotone
#print axioms CubeSite.faces
#print axioms CubeSite.allFaces
#print axioms CubeSite.cylinder
#print axioms GlueDiagonal.allTypes
#print axioms GlueDiagonal.impossible
#print axioms CubeSite.noIntervalForall
