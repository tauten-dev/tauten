// I-02: tauten's loop has read a key and has to hand it to a kernel whose event type is the product's.
pub fn pressed<K: tauten::Kernel>(key: char) -> tauten::Input<K> { tauten::Input::Event(key) }
