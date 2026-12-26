import QRot
import QBridge
noncomputable section
namespace PaperII.Chart
open PaperII.Regular PaperI

def patchPose (U : rotationGroup3) (a : Six) : Pose :=
  (fun i => tx a i, U * rot (fun i => ux a i))

def patchState (F : Jet) (A : Frame) (E : Sides) (U : rotationGroup3) (a : Six) : Result :=
  aug (pull F (rel A (frame E (patchPose U a))))
    (tensor (patchPose U a).1)
    (tensor fun ij => rotationMatrix (patchPose U a).2 ij.1 ij.2)

#print axioms patchState
