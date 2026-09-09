import LeanMqtt.Core.Codec
import LeanMqtt.Core.WithByteSize

namespace Mqtt

/-- The Payload of an MQTT control packet is currently unimplemented. -/
structure Payload (fh : FixedHeader) (vh : VarHeader) where
  -- TODO: Implement Payload variations

def Payload.serialize (_ : Payload fh vh) : List UInt8 := []
def Payload.parser : Parser (Payload fh vh) := pure {}

instance : Codec (Payload fh vh) where
  serialize := Payload.serialize
  parser    := Payload.parser

@[simp]
def Payload.byteSize (_ : Payload fh vh) : Nat := 0

instance : GetByteSize (Payload fh vh) where
  byteSize := Payload.byteSize

end Mqtt
