# De los prefijos originales a las reservas de 140 vértices

Los módulos se compilan en el orden Mixture14, Window14, Pool14, Match14, Table14 y Attach14. Las pruebas se encuentran en el espacio de nombres OddCoverShape.

## Una mezcla simultánea

Para cada eje, las marcas en la profundidad principal eligen una posición. Cada marca posterior se carga a la única fila, columna o pareja de rama y columna afectada. Si no afecta a ninguna celda activa se le puede asignar una posición ficticia. Para una base p y altura adicional a, los pesos de los a niveles posteriores se toman en unidades enteras como $(p-1)p^i$ con $0\le i<a$. Falta una unidad para sumar $p^a$, que se asigna a una posición fija. Al dividir por $p^a$ resulta una ley de probabilidad. Para el eje de 5 se multiplica la ley de columnas por la de bloques. Los índices son cinco filas, cuatro columnas y siete bloques, en este orden.

El teorema mixture_exists construye las posiciones principales y las dos leyes para una tabla inyectiva a cualquier altura suficiente. Usa las mismas posiciones de 135 y 225 en todas las etapas. Las cotas para X e Y son simultáneas para cada celda activa. Mixture.interpolate da la igualdad de las masas de capa para los 140 vértices con esos mismos pesos. Mixture.interpolate_area da la identidad correspondiente para las áreas.

## Subpesos y coordenadas

El teorema region_geometry produce una forma entre las seis y una región concreta preparada en toda etapa. Por cada eje superviviente de cada celda se conserva una proporción uniforme de la masa. Trim.total da la masa exacta y Trim.clip controla la intersección con todo prefijo adicional de profundidad admisible. El subpeso completo es el producto de ambos factores. Region.mix lo multiplica por los tres pesos de la celda y copia sus dos parámetros enteros de descuento.

Region.reserve_eq descompone la reserva de la ventana en una suma de las reservas por vértice. La escala de cada vértice incluye $3^{a+1}5^{b+1}$ y su probabilidad. El índice se calcula como $28r+7c+t$. La función Frame.idx identifica cada celda superviviente con el orden después de omitir la marca de 45, en cualquiera de las seis formas. Site.Matches exige coincidencia de la forma, el vértice principal y las dos marcas adicionales observadas. Los descuentos de 7 y 49 afectan a la cuenta superior y quedan fuera de esta coincidencia.

## Alcance

Las identidades de reserva condicionadas requieren la fila validada correspondiente. [Choose14.lean](../Lean/Choose14.lean) selecciona una fila dada una clave condicionada. [First14.lean](../Lean/First14.lean) trata la normalización de los cocientes para las doce filas iniciales. El paso pendiente se precisa en [Vertices14.md](Vertices14.md).

Region.reserve_table demuestra la identidad exacta para cualquier fila que cumpla OddCoverReserve.Valid y Site.Matches. El argumento usa la igualdad de los índices de las celdas y de las pérdidas enteras x e y. Region.attach acepta además la pertenencia de la fila y la cota superior de marginalBill con los descuentos elegidos. Con esos datos construye una Realization sobre la ventana original, con la compensación universal para cada uno de los tres pesos.
