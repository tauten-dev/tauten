// B-03: whoever writes `run` has the arguments and needs a command.
pub fn first_input<K: tauten::Kernel>(args: Vec<String>) -> tauten::Input<K> { tauten::Input::Start(args) }
